import { chromium } from '/tmp/pw-runner/node_modules/playwright-core/index.mjs';
import fs from 'node:fs';
import path from 'node:path';

const BASE_URL = process.env.E2E_BASE_URL || 'http://127.0.0.2:5179/app/lean';
const OUT_DIR = '/home/spark/distill-bidirectional/artifacts/browser-evidence';
fs.mkdirSync(OUT_DIR, { recursive: true });

const checks = [];
const consoleErrors = [];
const pageErrors = [];

function record(group, name, ok, detail = '') {
  checks.push({ group, name, ok, detail });
  console.log(`[${ok ? 'PASS' : 'FAIL'}] (${group}) ${name}${detail ? ' — ' + detail : ''}`);
}

const LEAN_JARGON_PATTERNS = [
  /\bsorry\b/i,
  /\btactic\b/i,
  /\brcases\b/,
  /\brfl\b/,
  /\bSet\.ext\b/,
  /\bOr\.inl\b/,
  /\bOr\.inr\b/,
  /\bFalse\.elim\b/,
  /\bTrue\.intro\b/,
  /unknown identifier/i,
  /failed to synthesize/i,
  /application type mismatch/i,
  /unsolved goals/i,
  /expected token/i,
  /\bProp\b/,
  /\bType\b/,
  /⊢/
];

function detectLeanJargon(text) {
  if (!text) return [];
  const hits = [];
  for (const re of LEAN_JARGON_PATTERNS) {
    const m = text.match(re);
    if (m) hits.push(m[0]);
  }
  return [...new Set(hits)];
}

async function typeRichMath(page, surface, text) {
  await surface.scrollIntoViewIfNeeded().catch(() => {});
  await surface.click();
  await page.waitForTimeout(80);
  const parts = text.split('$');
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i];
    if (i % 2 === 0) {
      if (part) await page.keyboard.insertText(part);
    } else {
      await page.keyboard.type('$');
      await page.waitForTimeout(150);
      const mathInput = /\\[A-Za-z]+$/.test(part) ? part + ' ' : part;
      await page.keyboard.type(mathInput, { delay: 8 });
      await page.waitForTimeout(120);
      await page.keyboard.press('ArrowRight');
      await page.waitForTimeout(100);
    }
  }
}

async function clearSurface(page, surface) {
  await surface.click();
  await page.waitForTimeout(60);
  await page.keyboard.press('Control+a');
  await page.waitForTimeout(60);
  await page.keyboard.press('Backspace');
  await page.waitForTimeout(100);
}

async function getMathValues(surface) {
  return await surface.locator('math-field').evaluateAll((els) =>
    els.map((el) => (el.value || el.getValue?.() || '').trim())
  );
}

async function clickDocMenu(page, itemRegex) {
  await page.getByRole('button', { name: 'Document menu' }).click();
  await page.waitForTimeout(180);
  await page.getByRole('menuitem', { name: itemRegex }).first().click();
  await page.waitForTimeout(250);
}

async function openComposer(page, kindLabel) {
  const addBtn = page.locator('button.canvas-add-btn').or(page.getByRole('button', { name: /\+ Add to document/i })).first();
  await addBtn.click();
  await page.waitForTimeout(200);
  const tab = page.locator('.composer-card .kind-tab', { hasText: new RegExp(`^${kindLabel}$`, 'i') }).first();
  if (await tab.count()) {
    await tab.click();
    await page.waitForTimeout(120);
  }
}

const browser = await chromium.launch({
  executablePath: '/usr/bin/chromium',
  headless: true,
  args: ['--no-sandbox', '--disable-setuid-sandbox']
});

try {
  const context = await browser.newContext({
    viewport: { width: 1440, height: 960 },
    permissions: ['clipboard-read', 'clipboard-write']
  });
  const page = await context.newPage();
  page.on('console', (m) => { if (m.type() === 'error') consoleErrors.push(m.text()); });
  page.on('pageerror', (e) => pageErrors.push(e.message));
  page.on('dialog', async (d) => { await d.accept(); });

  await page.goto(BASE_URL, { waitUntil: 'networkidle' });
  await page.waitForTimeout(2200);

  // Switch strictly to English-only mode and start a fresh document
  await page.locator('.mode-pill button', { hasText: /^Write$/i }).first().click();
  await page.waitForTimeout(300);
  await clickDocMenu(page, /New document/i);
  await page.waitForTimeout(1500);

  // ===================== (a) NESTED EXPRESSIONS & ZERO smartFence CORRUPTION =====================
  await openComposer(page, 'Passage');
  const compSurface = page.locator('.composer-card .rich-math-surface').first();

  await typeRichMath(
    page,
    compSurface,
    'Nested: $(A \\cup (B \\cap C))$, neg: $\\neg(x \\in A)$, set-builder: $\\{x \\mid x \\in A \\land x \\notin B\\}$.'
  );
  await page.waitForTimeout(250);

  const nestedVals = await getMathValues(compSurface);
  const smartFenceFlags = await compSurface.locator('math-field').evaluateAll((els) => els.map((el) => el.smartFence));
  const hasCorruptFence = nestedVals.some((v) => /\(A\)\s*\\?(cap|cup|∩|∪)/.test(v) || /\(\)\s*\\?(cap|cup)/.test(v));
  const nestedOk =
    nestedVals.length >= 3 &&
    nestedVals[0].includes('A') &&
    nestedVals[0].includes('cup') &&
    nestedVals[0].includes('cap') &&
    !hasCorruptFence;
  const negOk = nestedVals.length >= 3 && nestedVals[1].includes('neg') && nestedVals[1].includes('in') && nestedVals[1].includes('A');
  const setBuilderOk =
    nestedVals.length >= 3 &&
    nestedVals[2].includes('mid') &&
    nestedVals[2].includes('in') &&
    nestedVals[2].includes('land') &&
    nestedVals[2].includes('notin');

  record('a', 'smartFence disabled on all <math-field> elements', smartFenceFlags.length >= 3 && smartFenceFlags.every((f) => f === false), `smartFence=${JSON.stringify(smartFenceFlags)}`);
  record('a', 'Nested expression (A \\cup (B \\cap C)) renders without smartFence corruption', nestedOk, `val0="${nestedVals[0] || ''}"`);
  record('a', 'Negated membership \\neg(x \\in A) renders cleanly', negOk, `val1="${nestedVals[1] || ''}"`);
  record('a', 'Set-builder \\{x \\mid x \\in A \\land x \\notin B\\} renders cleanly', setBuilderOk, `val2="${nestedVals[2] || ''}"`);
  await page.screenshot({ path: path.join(OUT_DIR, 'mathlive_ext_01_nested_expressions.png'), fullPage: true });

  // ===================== (b) KEYBOARD NAVIGATION ACROSS TEXT <-> MATH BOUNDARIES =====================
  await clearSurface(page, compSurface);
  await typeRichMath(page, compSurface, 'Alpha $A \\cap B$ Beta');
  await page.waitForTimeout(200);

  // Cursor is currently in trailing text (" Beta"). Press ArrowLeft repeatedly to cross into math-field and then into leading text ("Alpha ")
  let enteredMathViaArrowLeft = false;
  let exitedMathLeftToLeadingText = false;
  for (let k = 0; k < 25; k++) {
    await page.keyboard.press('ArrowLeft');
    await page.waitForTimeout(30);
    const activeInfo = await page.evaluate(() => {
      const ae = document.activeElement;
      return { tag: ae?.tagName?.toLowerCase() || '', text: ae?.textContent || '' };
    });
    if (activeInfo.tag === 'math-field') {
      enteredMathViaArrowLeft = true;
    } else if (enteredMathViaArrowLeft && activeInfo.text.includes('Alpha')) {
      exitedMathLeftToLeadingText = true;
      break;
    }
  }

  // Now press ArrowRight repeatedly to cross back into math-field and then into trailing text (" Beta")
  let enteredMathViaArrowRight = false;
  let exitedMathRightToTrailingText = false;
  for (let k = 0; k < 25; k++) {
    await page.keyboard.press('ArrowRight');
    await page.waitForTimeout(30);
    const activeInfo = await page.evaluate(() => {
      const ae = document.activeElement;
      return { tag: ae?.tagName?.toLowerCase() || '', text: ae?.textContent || '' };
    });
    if (activeInfo.tag === 'math-field') {
      enteredMathViaArrowRight = true;
    } else if (enteredMathViaArrowRight && activeInfo.text.includes('Beta')) {
      exitedMathRightToTrailingText = true;
      break;
    }
  }
  record('b', 'ArrowLeft crosses text -> math -> leading text boundary', enteredMathViaArrowLeft && exitedMathLeftToLeadingText, `enteredMath=${enteredMathViaArrowLeft}, exitedToAlpha=${exitedMathLeftToLeadingText}`);
  record('b', 'ArrowRight crosses text -> math -> trailing text boundary', enteredMathViaArrowRight && exitedMathRightToTrailingText, `enteredMath=${enteredMathViaArrowRight}, exitedToBeta=${exitedMathRightToTrailingText}`);

  // ===================== (c) SELECTION & CUT/COPY/PASTE OF MIXED TEXT + INLINE MATH =====================
  await clearSurface(page, compSurface);
  await typeRichMath(page, compSurface, 'Claim $x \\in A \\cup B$ holds.');
  await page.waitForTimeout(200);

  // Select all & Copy
  await compSurface.click();
  await page.keyboard.press('Control+a');
  await page.waitForTimeout(100);
  await page.keyboard.press('Control+c');
  await page.waitForTimeout(150);

  const copiedText = await page.evaluate(() => navigator.clipboard.readText().catch(() => ''));
  // Clear and Paste back
  await clearSurface(page, compSurface);
  await page.waitForTimeout(100);
  await page.keyboard.press('Control+v');
  await page.waitForTimeout(250);

  const afterPasteMath = await getMathValues(compSurface);
  const afterPasteText = (await compSurface.innerText()).replace(/\n/g, ' ').trim();
  const copyPasteOk =
    copiedText.includes('Claim') &&
    afterPasteMath.length >= 1 &&
    afterPasteMath[0].includes('cup') &&
    afterPasteText.includes('Claim') &&
    afterPasteText.includes('holds.');
  record('c', 'Select-all, Copy, and Paste preserves mixed text + inline math', copyPasteOk, `copied="${copiedText}", pastedMath=${JSON.stringify(afterPasteMath)}, pastedText="${afterPasteText}"`);

  // Test Cut + Paste
  await compSurface.click();
  await page.keyboard.press('Control+a');
  await page.waitForTimeout(80);
  await page.keyboard.press('Control+x');
  await page.waitForTimeout(150);
  const mathCountAfterCut = await compSurface.locator('math-field').count();
  await page.keyboard.press('Control+v');
  await page.waitForTimeout(250);
  const mathCountAfterCutPaste = await compSurface.locator('math-field').count();
  record('c', 'Cut clears mixed content and Paste restores inline math', mathCountAfterCut === 0 && mathCountAfterCutPaste >= 1, `afterCut=${mathCountAfterCut}, afterPaste=${mathCountAfterCutPaste}`);

  // ===================== (d) UNDO / REDO OF INLINE MATH EDITS =====================
  await clearSurface(page, compSurface);
  await typeRichMath(page, compSurface, 'Start $A \\cap B$ end');
  await page.waitForTimeout(600); // > 450ms debounce for undo snapshot
  // Edit inside math-field: append \cup C
  const mf = compSurface.locator('math-field').first();
  const mfBox = await mf.boundingBox();
  if (mfBox) {
    await page.mouse.click(mfBox.x + mfBox.width * 0.85, mfBox.y + mfBox.height * 0.5);
    await page.waitForTimeout(150);
    await page.keyboard.type('\\cup C', { delay: 10 });
    await page.waitForTimeout(250);
  }
  const valAfterEdit = (await getMathValues(compSurface))[0] || '';
  await page.keyboard.press('Control+z');
  await page.waitForTimeout(250);
  const valAfterUndo = (await getMathValues(compSurface))[0] || '';
  await page.keyboard.press('Control+Shift+z');
  await page.waitForTimeout(250);
  const valAfterRedo = (await getMathValues(compSurface))[0] || '';

  const undoWorked = valAfterEdit.includes('cup') && !valAfterUndo.includes('cup');
  const redoWorked = valAfterRedo.includes('cup') || valAfterRedo === valAfterEdit;
  record('d', 'Undo/redo reverts and reapplies inline math edits', undoWorked && redoWorked, `afterEdit="${valAfterEdit}", afterUndo="${valAfterUndo}", afterRedo="${valAfterRedo}"`);

  // Close Passage composer without submitting
  const closeBtn = page.locator('.composer-card .close-btn').first();
  if (await closeBtn.count()) await closeBtn.click();
  await page.waitForTimeout(150);

  // ===================== (e) SAVE/RELOAD PERSISTENCE & REOPENING EXISTING MATH FOR INLINE EDITING =====================
  await openComposer(page, 'Theorem');
  const titleInput = page.locator('.composer-card input[type="text"]').first();
  await titleInput.fill('MathlivePersistenceTest');
  const thmSurface = page.locator('.composer-card .rich-math-surface').first();
  await typeRichMath(page, thmSurface, 'For any sets $A$ and $B$, $A \\cap B \\subseteq A$.');
  await page.locator('.composer-card button[type="submit"]').first().click();
  await page.waitForTimeout(2200);

  const thmCard = page.locator('article.decl-block').filter({ has: page.locator('[title*="mathlive_persistence_test" i], [title*="MathlivePersistenceTest" i]') }).first();
  if (await thmCard.count()) {
    const editProofBtn = thmCard.getByRole('button', { name: /Edit proof/i }).first();
    if ((await editProofBtn.count()) > 0 && (await thmCard.locator('.inline-leaf-author .rich-math-surface').count()) === 0) {
      await editProofBtn.click();
      await page.waitForTimeout(150);
    }
    const pSurf = thmCard.locator('.inline-leaf-author .rich-math-surface').first();
    await typeRichMath(page, pSurf, 'Let $x \\in A \\cap B$.');
    await page.keyboard.press('Enter');
    await page.waitForTimeout(2000);
    await typeRichMath(page, pSurf, 'Hence $x \\in A$.');
    await page.keyboard.press('Enter');
    await page.waitForTimeout(2200);
  }

  const verifiedBeforeReload = (await thmCard.locator('text=Verified').count()) > 0;
  await clickDocMenu(page, /^Save\b/i);
  await page.waitForTimeout(500);
  await page.reload({ waitUntil: 'networkidle' });
  await page.locator('article.decl-block').first().waitFor({ state: 'visible', timeout: 15000 });
  await page.waitForTimeout(2000);

  const thmReloaded = page.locator('article.decl-block').filter({ has: page.locator('[title*="mathlive_persistence_test" i], [title*="MathlivePersistenceTest" i]') }).first();
  const verifiedAfterReload = (await thmReloaded.locator('text=Verified').count()) > 0;

  // Reopen existing theorem statement in composer to confirm math fields load pre-populated and editable
  const editDeclBtn = thmReloaded.locator('.decl-header button[title^="Edit "]').first();
  let reopenedMathCount = 0;
  let reopenedMathVals = [];
  if (await editDeclBtn.count()) {
    await editDeclBtn.click();
    await page.waitForTimeout(300);
    const reopenSurf = page.locator('.composer-card .rich-math-surface').first();
    reopenedMathVals = await getMathValues(reopenSurf);
    reopenedMathCount = reopenedMathVals.length;
    await page.screenshot({ path: path.join(OUT_DIR, 'mathlive_ext_02_reopened_statement.png'), fullPage: true });
    const cBtn = page.locator('.composer-card .close-btn').first();
    if (await cBtn.count()) await cBtn.click();
    await page.waitForTimeout(150);
  }
  record('e', 'Save/reload preserves verified theorem and reopens existing math in inline <math-field>s', verifiedBeforeReload && verifiedAfterReload && reopenedMathCount >= 1, `before=${verifiedBeforeReload}, after=${verifiedAfterReload}, reopenedMath=${JSON.stringify(reopenedMathVals)}`);

  // ===================== (f) SEMANTIC CORRESPONDENCE INVALIDATION & "Reword only" =====================
  // 1) Click Edit on the second proof step and use "Reword only" -> must flag "Unverified wording"
  const editStepBtns = thmReloaded.locator('.step-actions button[title*="Edit"], .step-actions button[aria-label*="Edit"]');
  const stepBtnCount = await editStepBtns.count();
  let rewordFlagged = false;
  let rewordDetail = '';
  if (stepBtnCount >= 2) {
    await editStepBtns.nth(1).click();
    await page.waitForTimeout(250);
    const stepSurf = thmReloaded.locator('.inline-edit-form .rich-math-surface').first();
    await clearSurface(page, stepSurf);
    await typeRichMath(page, stepSurf, 'Clearly $x \\in A$ holds.');
    const rewordBtn = thmReloaded.locator('.inline-edit-form button', { hasText: /Keep wording only|Reword only/i }).first();
    if (await rewordBtn.count()) {
      await rewordBtn.click();
      await page.waitForTimeout(500);
      const pillCount = await thmReloaded.locator('.correspondence-pill.unverified', { hasText: /Unverified wording/i }).count();
      rewordFlagged = pillCount > 0;
      rewordDetail = `unverifiedPillCount=${pillCount}`;
    } else {
      rewordDetail = 'Reword only button not found';
    }
  } else {
    rewordDetail = `only ${stepBtnCount} edit step buttons found`;
  }
  record('f', '"Reword only" flags step with "Unverified wording" badge', rewordFlagged, rewordDetail);
  await page.screenshot({ path: path.join(OUT_DIR, 'mathlive_ext_03_reword_unverified.png'), fullPage: true });

  // 2) Edit the verified proof step semantically to a wrong/different claim (`Hence $x \in B$.`) and Apply -> must reject or invalidate correspondence (NOT stay silently Verified with wrong English)
  let semanticInvalidationOk = false;
  let semanticDetail = '';
  if (stepBtnCount >= 2) {
    await editStepBtns.nth(1).click();
    await page.waitForTimeout(250);
    const stepSurf = thmReloaded.locator('.inline-edit-form .rich-math-surface').first();
    await clearSurface(page, stepSurf);
    await typeRichMath(page, stepSurf, 'Hence $x \\in B$.');
    const applyBtn = thmReloaded.locator('.inline-edit-form button.inline-edit-btn', { hasText: /Save|Apply/i }).first();
    await applyBtn.click();
    await page.waitForTimeout(2200);

    const permVisible = (await thmReloaded.locator('.permission-bar').count()) > 0;
    const badgeNow = (await thmReloaded.locator('.verify-badge').first().innerText().catch(() => '')).trim();
    const stepTextNow = (await thmReloaded.locator('.step-root').first().innerText().catch(() => '')).trim();
    // Valid outcomes: either Lean rejects the mismatched claim with a permission/clarification bar (and does NOT display "Hence x ∈ B" as Verified), OR the theorem is no longer Verified.
    const silentlyWrongAndVerified = badgeNow === 'Verified' && /x\s*∈\s*B/.test(stepTextNow) && !permVisible;
    semanticInvalidationOk = !silentlyWrongAndVerified && (permVisible || badgeNow !== 'Verified');
    semanticDetail = `permVisible=${permVisible}, badge=${badgeNow}, silentlyWrongAndVerified=${silentlyWrongAndVerified}`;
    if (permVisible) {
      const dismiss = thmReloaded.locator('.permission-bar .perm-dismiss').first();
      if (await dismiss.count()) await dismiss.click();
    }
  }
  record('f', 'Semantic edit of verified proof step to wrong claim is rejected or invalidates verification', semanticInvalidationOk, semanticDetail);

  // ===================== (g) NOVICE DISCOVERABILITY & ZERO LEAN JARGON AUDIT =====================
  // Check all visible English-only panes: .proof-pane, .context-pane, .diagnostics-pane
  const proofPaneText = (await page.locator('.proof-pane').allInnerTexts().catch(() => [])).join('\n');
  const contextPaneText = (await page.locator('.context-pane').allInnerTexts().catch(() => [])).join('\n');
  const diagPaneText = (await page.locator('.diagnostics-pane').allInnerTexts().catch(() => [])).join('\n');

  // Also open Composer modal and inspect its text + novice discoverability (tabs, + math helper, placeholders)
  await openComposer(page, 'Theorem');
  const composerText = (await page.locator('.composer-card').allInnerTexts().catch(() => [])).join('\n');
  const mathHelperCount = await page.locator('.composer-card button[aria-label*="math"], .composer-card button[title*="math"], .composer-card button:has-text("+ math"), .composer-card button:has-text("∈")').count();
  const hasPlaceholders = (await page.locator('.composer-card [placeholder], .composer-card .math-placeholder').count()) > 0;
  await page.screenshot({ path: path.join(OUT_DIR, 'mathlive_ext_04_novice_composer_audit.png'), fullPage: true });
  const closeBtn2 = page.locator('.composer-card .close-btn').first();
  if (await closeBtn2.count()) await closeBtn2.click();

  const leaksProof = detectLeanJargon(proofPaneText);
  const leaksContext = detectLeanJargon(contextPaneText);
  const leaksDiag = detectLeanJargon(diagPaneText);
  const leaksComposer = detectLeanJargon(composerText);
  const allLeaks = [...new Set([...leaksProof, ...leaksContext, ...leaksDiag, ...leaksComposer])];

  record('g', 'Novice discoverability: composer modal provides math helper button and guidance placeholders', mathHelperCount > 0 && hasPlaceholders, `mathHelperCount=${mathHelperCount}, hasPlaceholders=${hasPlaceholders}`);
  record('g', 'Zero Lean jargon across .proof-pane, .context-pane, .diagnostics-pane, and composer modal', allLeaks.length === 0, allLeaks.length === 0 ? 'clean (0 leaks)' : `leaks=${JSON.stringify(allLeaks)}`);

  const passedCount = checks.filter((c) => c.ok).length;
  const summary = {
    timestamp: new Date().toISOString(),
    passedCount,
    total: checks.length,
    allPassed: passedCount === checks.length,
    checks,
    consoleErrors,
    pageErrors
  };
  fs.writeFileSync(path.join(OUT_DIR, 'mathlive_extended_results.json'), JSON.stringify(summary, null, 2));

  console.log(`\n=== MATHLIVE EXTENDED SUMMARY: ${passedCount}/${checks.length} PASSED ===`);
  console.log(`Console errors: ${consoleErrors.length}, Page errors: ${pageErrors.length}`);
} finally {
  await browser.close();
}
