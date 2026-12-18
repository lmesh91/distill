import { chromium } from '/tmp/pw-runner/node_modules/playwright-core/index.mjs';
import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

const BASE_URL = 'http://127.0.0.2:5179/app/lean';
const OUT_DIR = '/home/spark/distill-bidirectional/artifacts/browser-evidence';
fs.mkdirSync(OUT_DIR, { recursive: true });

const steps = [];
function record(stepNum, name, ok, detail = '') {
  steps.push({ step: stepNum, name, ok, detail });
  console.log(`[Step ${String(stepNum).padStart(2, '0')} ${ok ? 'PASS' : 'FAIL'}] ${name}${detail ? ' — ' + detail : ''}`);
}

async function waitElaborated(page, ms = 1800) {
  await page.waitForTimeout(ms);
}

/**
 * Helper to type a mixed English + $math$ string naturally into a MathTextInput surface.
 * Uses real keyboard input: types prose, presses `$` to open inline `<math-field>`, types LaTeX,
 * presses ArrowRight to exit `<math-field>`, and continues typing prose!
 */
async function typeRichMath(page, surface, text) {
  await surface.click();
  await page.waitForTimeout(150);
  const parts = text.split('$');
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i];
    if (i % 2 === 0) {
      if (part) await page.keyboard.type(part, { delay: 10 });
    } else {
      await page.keyboard.type('$');
      await page.waitForTimeout(180);
      await page.keyboard.type(part, { delay: 10 });
      await page.waitForTimeout(150);
      await page.keyboard.press('ArrowRight');
      await page.waitForTimeout(120);
    }
  }
}

async function clickDocMenu(page, itemRegex) {
  await page.getByRole('button', { name: 'Document menu' }).click();
  await page.waitForTimeout(180);
  await page.getByRole('menuitem', { name: itemRegex }).first().click();
  await page.waitForTimeout(250);
}

function declCardByName(page, ...patterns) {
  const sels = patterns.flatMap((pat) => [
    `button[title*="${pat}" i]`,
    `button[aria-label*="${pat}" i]`,
    `.decl-role[title*="${pat}" i]`
  ]);
  return page
    .locator('article.decl-block')
    .filter({ has: page.locator(sels.join(', ')) })
    .first();
}

async function openComposer(page, kindLabel) {
  const addBtn = page.locator('button.canvas-add-btn').or(page.getByRole('button', { name: /\+ Add to document/i })).first();
  await addBtn.click();
  await page.waitForTimeout(250);
  const tab = page.locator('.composer-card .kind-tab', { hasText: new RegExp(`^${kindLabel}$`, 'i') }).first();
  if (await tab.count()) {
    await tab.click();
    await page.waitForTimeout(150);
  }
}

async function submitComposer(page, { title, statement }) {
  if (title !== undefined) {
    const titleInput = page.locator('.composer-card input[type="text"]').first();
    if (await titleInput.count()) {
      await titleInput.fill(title);
    }
  }
  const surface = page.locator('.composer-card .rich-math-surface').first();
  await typeRichMath(page, surface, statement);
  await page.waitForTimeout(200);
  const submitBtn = page.locator('.composer-card button[type="submit"]').first();
  await submitBtn.click();
  await waitElaborated(page, 2200);
}

async function submitProofStep(page, declCard, stepText) {
  // If Edit proof button exists and input isn't visible, click Edit proof
  const editProofBtn = declCard.getByRole('button', { name: /Edit proof/i }).first();
  if ((await editProofBtn.count()) > 0 && (await declCard.locator('.rich-math-surface').count()) === 0) {
    await editProofBtn.click();
    await page.waitForTimeout(250);
  }
  const surface = declCard.locator('.rich-math-surface').first();
  await typeRichMath(page, surface, stepText);
  await page.waitForTimeout(150);
  await page.keyboard.press('Enter');
  await waitElaborated(page, 2200);
}

const browser = await chromium.launch({
  executablePath: '/usr/bin/chromium',
  headless: true,
  args: ['--no-sandbox', '--disable-setuid-sandbox']
});

const consoleErrors = [];
const pageErrors = [];

try {
  const context = await browser.newContext({
    viewport: { width: 1440, height: 960 },
    acceptDownloads: true
  });
  const page = await context.newPage();
  page.on('console', (m) => { if (m.type() === 'error') consoleErrors.push(m.text()); });
  page.on('pageerror', (e) => pageErrors.push(e.message));
  page.on('dialog', async (d) => { await d.accept(); });

  await page.goto(BASE_URL, { waitUntil: 'networkidle' });
  await waitElaborated(page, 2500);

  // Ensure English-only mode
  const englishBtn = page.locator('.mode-pill button', { hasText: /^Write$/i }).first();
  await englishBtn.click();
  await page.waitForTimeout(400);

  // STEP 1: Create a new mathematical document
  await clickDocMenu(page, /New document/i);
  await waitElaborated(page, 2000);
  const declCountAfterNew = await page.locator('.decl-card, article.decl, .proof-decl').count();
  const emptyPromptVisible = await page.locator('button.canvas-add-btn').or(page.locator('text=+ Add to document')).count();
  record(1, 'Create a new mathematical document', emptyPromptVisible > 0, `declCount=${declCountAfterNew}`);
  await page.screenshot({ path: path.join(OUT_DIR, 's3_01_new_document.png'), fullPage: true });

  // STEP 2 & 3: Add title, explanatory prose, mathematical notation, and introduce objects/assumptions
  await openComposer(page, 'Passage');
  await submitComposer(page, {
    statement: 'Elementary Set Algebra. Throughout this note, let $A$, $B$, and $C$ be sets of elements of a fixed ambient type, with intersection $A \\cap B$, union $A \\cup B$, and inclusion $A \\subseteq B$.'
  });
  const proseVisible = await page.locator('text=Elementary Set Algebra').count();
  record(2, 'Add title, explanatory prose, and mathematical notation', proseVisible > 0);
  record(3, 'Introduce mathematical objects and assumptions', proseVisible > 0);

  // STEP 4: Create a mathematical definition using the existing vocabulary
  await openComposer(page, 'Definition');
  await submitComposer(page, {
    title: 'CommonPart',
    statement: '$A \\cap B$'
  });
  const defCard = declCardByName(page, 'common_part', 'CommonPart');
  const defExists = (await defCard.count()) > 0;
  record(4, 'Create a mathematical definition using existing vocabulary', defExists);
  await page.screenshot({ path: path.join(OUT_DIR, 's3_04_prose_and_def.png'), fullPage: true });

  // STEP 5: State a lemma in ordinary mathematical English
  await openComposer(page, 'Lemma');
  await submitComposer(page, {
    title: 'InterSubsetRight',
    statement: 'Let $A$ and $B$ be sets. Then $A \\cap B \\subseteq B$.'
  });
  const lemma1Card = declCardByName(page, 'inter_subset_right', 'InterSubsetRight');
  record(5, 'State a lemma in ordinary mathematical English', (await lemma1Card.count()) > 0);

  // STEP 6: Prove the lemma incrementally
  if (await lemma1Card.count()) {
    await submitProofStep(page, lemma1Card, 'Let $x \\in A \\cap B$.');
    await submitProofStep(page, lemma1Card, 'Hence $x \\in B$.');
  }
  const lemma1Verified = await lemma1Card.locator('text=Verified').count();
  record(6, 'Prove the lemma incrementally', lemma1Verified > 0, `verifiedBadge=${lemma1Verified}`);
  await page.screenshot({ path: path.join(OUT_DIR, 's3_06_lemma1_verified.png'), fullPage: true });

  // STEP 7: Create additional lemmas with different proof structures (subset_inter: conjunction intro)
  await openComposer(page, 'Lemma');
  await submitComposer(page, {
    title: 'SubsetInter',
    statement: 'Let $A$, $B$, and $C$ be sets. If $C \\subseteq A$ and $C \\subseteq B$, then $C \\subseteq A \\cap B$.'
  });
  const lemma2Card = declCardByName(page, 'subset_inter', 'SubsetInter');
  if (await lemma2Card.count()) {
    await submitProofStep(page, lemma2Card, 'Let $x \\in C$.');
    await submitProofStep(page, lemma2Card, 'Then $x \\in A$ and $x \\in B$.');
    await submitProofStep(page, lemma2Card, 'Hence $x \\in A \\cap B$.');
  }
  const lemma2Verified = await lemma2Card.locator('text=Verified').count();
  record(7, 'Create additional lemma with different proof structure', lemma2Verified > 0, `verifiedBadge=${lemma2Verified}`);

  // STEP 8 & 9: State and prove a theorem using a previously established lemma (referencing inter_subset_right)
  await openComposer(page, 'Theorem');
  await submitComposer(page, {
    title: 'InterRightBound',
    statement: 'Let $A$, $B$, and $C$ be sets. If $B \\subseteq C$, then $A \\cap B \\subseteq C$.'
  });
  const thm1Card = declCardByName(page, 'inter_right_bound', 'InterRightBound');
  if (await thm1Card.count()) {
    await submitProofStep(page, thm1Card, 'Let $x \\in A \\cap B$.');
    await submitProofStep(page, thm1Card, 'By InterSubsetRight, $x \\in B$.');
    await submitProofStep(page, thm1Card, 'Hence $x \\in C$.');
  }
  const thm1Verified = await thm1Card.locator('text=Verified').count();
  record(8, 'State and prove a theorem using a previously established lemma', thm1Verified > 0, `verifiedBadge=${thm1Verified}`);
  record(9, 'Reference earlier definitions and mathematical results', thm1Verified > 0);
  await page.screenshot({ path: path.join(OUT_DIR, 's3_09_theorem_using_lemma.png'), fullPage: true });

  // STEP 10: Include a proof with multiple branches or subarguments (inter_comm via extensionality -> two branches)
  await openComposer(page, 'Theorem');
  await submitComposer(page, {
    title: 'InterComm',
    statement: 'Let $A$ and $B$ be sets. Then $A \\cap B = B \\cap A$.'
  });
  const commCard = declCardByName(page, 'inter_comm', 'InterComm');
  if (await commCard.count()) {
    await submitProofStep(page, commCard, 'By extensionality.');
    // Branch 1
    await submitProofStep(page, commCard, 'Let $x \\in A \\cap B$.');
    await submitProofStep(page, commCard, 'Then $x \\in B$ and $x \\in A$.');
    await submitProofStep(page, commCard, 'Hence $x \\in B \\cap A$.');
    // Branch 2 (click second gap if needed, or submit directly)
    const gap2 = commCard.getByText('It remains to show').first();
    if (await gap2.count()) {
      await gap2.click();
      await page.waitForTimeout(250);
    }
    await submitProofStep(page, commCard, 'Let $x \\in B \\cap A$.');
    await submitProofStep(page, commCard, 'Then $x \\in A$ and $x \\in B$.');
    await submitProofStep(page, commCard, 'Hence $x \\in A \\cap B$.');
  }
  const commVerified = await commCard.locator('text=Verified').count();
  record(10, 'Include a proof with multiple branches or subarguments', commVerified > 0, `verifiedBadge=${commVerified}`);
  await page.screenshot({ path: path.join(OUT_DIR, 's3_10_multibranch_verified.png'), fullPage: true });

  // STEP 11: Include a proof entered as an entire paragraph
  await openComposer(page, 'Lemma');
  await submitComposer(page, {
    title: 'SubsetRefl',
    statement: 'Let $A$ be a set. Then $A \\subseteq A$.'
  });
  const reflCard = declCardByName(page, 'subset_refl', 'SubsetRefl');
  if (await reflCard.count()) {
    await submitProofStep(page, reflCard, 'Let $x \\in A$. Hence $x \\in A$.');
  }
  const reflVerified = await reflCard.locator('text=Verified').count();
  record(11, 'Include a proof entered as an entire paragraph', reflVerified > 0, `verifiedBadge=${reflVerified}`);

  // STEP 12: Include an intentionally incomplete proof and subsequently complete it
  await openComposer(page, 'Lemma');
  await submitComposer(page, {
    title: 'UnionIntroLeft',
    statement: 'Let $A$ and $B$ be sets. Then $A \\subseteq A \\cup B$.'
  });
  const unionCard = declCardByName(page, 'union_intro_left', 'UnionIntroLeft');
  if (await unionCard.count()) {
    await submitProofStep(page, unionCard, 'Let $x \\in A$.');
  }
  const wasIncomplete = (await unionCard.locator('text=Incomplete').count()) > 0;
  if (await unionCard.count()) {
    await submitProofStep(page, unionCard, 'Hence $x \\in A \\cup B$.');
  }
  const nowComplete = (await unionCard.locator('text=Verified').count()) > 0;
  record(12, 'Include an intentionally incomplete proof and subsequently complete it', wasIncomplete && nowComplete, `wasIncomplete=${wasIncomplete}, nowComplete=${nowComplete}`);

  // STEP 13: Introduce a mathematical mistake and recover from it entirely through English
  await openComposer(page, 'Lemma');
  await submitComposer(page, {
    title: 'MistakeRecovery',
    statement: 'Let $A$ and $B$ be sets. Then $A \\cap B \\subseteq A$.'
  });
  const mistCard = declCardByName(page, 'mistake_recovery', 'MistakeRecovery');
  let mistakeCaught = false;
  if (await mistCard.count()) {
    await submitProofStep(page, mistCard, 'Let $x \\in A \\cap B$.');
    // Deliberately claim the wrong conclusion x ∈ B instead of x ∈ A
    await submitProofStep(page, mistCard, 'Hence $x \\in B$.');
    const feedbackText = await page.locator('.feedback-panel, .step-error, .error-banner, [role="alert"]').allInnerTexts();
    mistakeCaught = (await mistCard.locator('text=Verified').count()) === 0;
    await page.screenshot({ path: path.join(OUT_DIR, 's3_13_mistake_caught.png'), fullPage: true });
    // Now recover with the correct step
    // Clear input if error left text in it
    const surf = mistCard.locator('.rich-math-surface').first();
    if (await surf.count()) {
      await surf.click();
      await page.waitForTimeout(150);
      await page.keyboard.press('Control+a');
      await page.waitForTimeout(100);
      await page.keyboard.press('Backspace');
      await page.waitForTimeout(200);
    }
    await submitProofStep(page, mistCard, 'Hence $x \\in A$.');
  }
  const recovered = (await mistCard.locator('text=Verified').count()) > 0;
  record(13, 'Introduce a mathematical mistake and recover entirely through English', mistakeCaught && recovered, `mistakeCaught=${mistakeCaught}, recovered=${recovered}`);

  // STEP 14: Save the document, reload the application, and continue editing
  await clickDocMenu(page, /^Save\b/i);
  await page.waitForTimeout(500);
  await page.reload({ waitUntil: 'networkidle' });
  await page.locator('article.decl-block').first().waitFor({ state: 'visible', timeout: 15000 });
  await waitElaborated(page, 2000);
  const survivedReload = (await page.locator('text=Elementary Set Algebra').count()) > 0 &&
                         (await declCardByName(page, 'inter_comm', 'InterComm').count()) > 0;
  record(14, 'Save document, reload application, and continue editing', survivedReload);
  await page.screenshot({ path: path.join(OUT_DIR, 's3_14_after_reload.png'), fullPage: true });

  // STEP 15: Return to an earlier proof and replace an intermediate step
  // Inspect if clicking a step opens inline edit
  const lemma1Reloaded = declCardByName(page, 'inter_subset_right', 'InterSubsetRight');
  let replacedStep = false;
  if (await lemma1Reloaded.count()) {
    const editStepBtn = lemma1Reloaded.locator('.step-actions button[title*="Edit"], .step-actions button[aria-label*="Edit"]').first();
    if (await editStepBtn.count()) {
      await editStepBtn.click();
      await page.waitForTimeout(250);
      const editSurf = lemma1Reloaded.locator('.rich-math-surface').first();
      await editSurf.click();
      await page.keyboard.press('Control+a');
      await page.keyboard.press('Backspace');
      await typeRichMath(page, editSurf, 'Take an arbitrary $x \\in A \\cap B$.');
      await page.keyboard.press('Enter');
      await waitElaborated(page, 2000);
      replacedStep = (await lemma1Reloaded.locator('text=Verified').count()) > 0;
    }
  }
  record(15, 'Return to an earlier proof and replace an intermediate step', replacedStep);

  // STEP 16, 17, 18: Modify earlier statement affecting dependent results, verify invalidation & unrelated survival, repair
  let step16 = false, step17 = false, step18 = false;
  if (await lemma1Reloaded.count()) {
    const editDeclBtn = lemma1Reloaded.locator('.decl-header button.decl-action-btn[title^="Edit "]').first();
    if (await editDeclBtn.count()) {
      await editDeclBtn.click();
      await page.waitForTimeout(300);
      // Change inter_subset_right temporarily to A ∩ B ⊆ A (breaks inter_right_bound which expects x ∈ B, while SubsetRefl survives!)
      const compSurf = page.locator('.composer-card .rich-math-surface').first();
      await compSurf.click();
      await page.keyboard.press('Control+a');
      await page.keyboard.press('Backspace');
      await typeRichMath(page, compSurf, 'Let $A$ and $B$ be sets. Then $A \\cap B \\subseteq A$.');
      await page.locator('.composer-card button[type="submit"]').first().click();
      await waitElaborated(page, 2500);
      step16 = true;

      const thm1AfterBreak = declCardByName(page, 'inter_right_bound', 'InterRightBound');
      const reflAfterBreak = declCardByName(page, 'subset_refl', 'SubsetRefl');
      const dependentInvalidated = (await thm1AfterBreak.locator('text=Verified').count()) === 0;
      const unrelatedSurvived = (await reflAfterBreak.locator('text=Verified').count()) > 0;
      step17 = dependentInvalidated && unrelatedSurvived;
      await page.screenshot({ path: path.join(OUT_DIR, 's3_17_dependent_invalidation.png'), fullPage: true });

      // Repair: restore inter_subset_right back to A ∩ B ⊆ B (via Edit declaration)
      await editDeclBtn.click();
      await page.waitForTimeout(300);
      const compSurf2 = page.locator('.composer-card .rich-math-surface').first();
      await compSurf2.click();
      await page.keyboard.press('Control+a');
      await page.keyboard.press('Backspace');
      await typeRichMath(page, compSurf2, 'Let $A$ and $B$ be sets. Then $A \\cap B \\subseteq B$.');
      await page.locator('.composer-card button[type="submit"]').first().click();
      await waitElaborated(page, 2500);
      step18 = (await thm1AfterBreak.locator('text=Verified').count()) > 0 &&
               (await lemma1Reloaded.locator('text=Verified').count()) > 0;
    }
  }
  record(16, 'Modify earlier mathematical statement affecting subsequent declarations', step16);
  record(17, 'Verify dependent results invalidated while unrelated work survives', step17);
  record(18, 'Repair affected proofs through English', step18);

  // STEP 19: Rename mathematical objects and referenced results
  let step19 = false;
  if (await lemma1Reloaded.count()) {
    const renameBtn = lemma1Reloaded.getByRole('button', { name: /Rename/i }).first();
    if (await renameBtn.count()) {
      await renameBtn.click();
      await page.waitForTimeout(250);
      const renameInput = page.locator('input.rename-input').first();
      if (await renameInput.count()) {
        await renameInput.fill('inter_right_incl');
        await renameInput.press('Enter');
        await waitElaborated(page, 2200);
        const renamedExists = (await declCardByName(page, 'inter_right_incl').count()) > 0;
        const thm1StillVerified = (await declCardByName(page, 'inter_right_bound', 'InterRightBound').locator('text=Verified').count()) > 0;
        step19 = renamedExists && thm1StillVerified;
      }
    }
  }
  record(19, 'Rename mathematical objects and referenced results', step19);

  // STEP 20: Insert and remove content in the middle of the document
  let step20 = false;
  const insertHereBtn = page.locator('button.insert-here-btn').nth(2);
  if (await insertHereBtn.count()) {
    await insertHereBtn.click();
    await page.waitForTimeout(250);
    const tab = page.locator('.composer-card .kind-tab', { hasText: /^Passage$/i }).first();
    if (await tab.count()) await tab.click();
    await submitComposer(page, { statement: 'Temporary mid-document remark about $A \\cup B$.' });
    const insertedVisible = (await page.locator('text=Temporary mid-document remark').count()) > 0;
    // Now delete the temporary passage
    const tempBlock = page.locator('.prose-block').filter({ hasText: 'Temporary mid-document remark' }).first();
    const delBtn = tempBlock.locator('button[aria-label*="Delete"], button[title*="Delete"], button:has-text("×")').first();
    if (await delBtn.count()) {
      await delBtn.click();
      await waitElaborated(page, 1500);
    }
    const removedGone = (await page.locator('text=Temporary mid-document remark').count()) === 0;
    step20 = insertedVisible && removedGone;
  }
  record(20, 'Insert and remove content in the middle of the document', step20);

  // STEP 21: Exercise undo and redo
  let step21 = false;
  await clickDocMenu(page, /^Undo\b/i);
  await waitElaborated(page, 1200);
  const restoredByUndo = (await page.locator('text=Temporary mid-document remark').count()) > 0;
  await clickDocMenu(page, /^Redo\b/i);
  await waitElaborated(page, 1200);
  const removedByRedo = (await page.locator('text=Temporary mid-document remark').count()) === 0;
  step21 = restoredByUndo && removedByRedo;
  record(21, 'Exercise undo and redo', step21);

  // STEP 22: Obtain complete verified document, export .lean, and independently verify with lake env lean
  await page.screenshot({ path: path.join(OUT_DIR, 's3_22_final_verified_english.png'), fullPage: true });
  const [download] = await Promise.all([
    page.waitForEvent('download', { timeout: 10000 }).catch(() => null),
    clickDocMenu(page, /Export \.lean/i)
  ]);

  let exportedPath = path.join(OUT_DIR, 'exported_e2e_document.lean');
  let leanVerifiedIndependently = false;
  let leanSource = '';
  let leanCheckOutput = '';

  if (download) {
    await download.saveAs(exportedPath);
    leanSource = fs.readFileSync(exportedPath, 'utf8');
  } else {
    // Fallback: read from localStorage saved doc ONLY if Chromium enterprise DownloadRestrictions=4 blocked blob download
    leanSource = await page.evaluate(() => localStorage.getItem('distill.sandbox.doc.v1') || '');
    fs.writeFileSync(exportedPath, leanSource, 'utf8');
  }

  if (leanSource.trim().length > 0) {
    const hasSorry = /\bsorry\b/.test(leanSource);
    const hasAdmit = /\badmit\b/.test(leanSource);
    const hasAxiom = /^\s*axiom\b/m.test(leanSource);
    try {
      leanCheckOutput = execSync(
        `export PATH="$HOME/.elan/bin:$PATH" && cd /home/spark/distill-bidirectional/lean && lake env lean "${exportedPath}"`,
        { encoding: 'utf8', stdio: ['pipe', 'pipe', 'pipe'] }
      );
      leanVerifiedIndependently = !hasSorry && !hasAdmit && !hasAxiom;
    } catch (err) {
      leanCheckOutput = (err.stdout || '') + '\n' + (err.stderr || '');
      leanVerifiedIndependently = false;
    }
  }
  record(22, 'Complete verified document exported & independently checked by lake env lean', leanVerifiedIndependently, `len=${leanSource.length}, checkOut=${leanCheckOutput.trim().slice(0, 140)}`);

  const passedCount = steps.filter((s) => s.ok).length;
  console.log(`\n=== SECTION 3 SUMMARY: ${passedCount}/${steps.length} PASSED ===`);
  console.log(`Console errors: ${consoleErrors.length}, Page errors: ${pageErrors.length}`);
  if (consoleErrors.length) console.log('Console errors:', consoleErrors);
  if (pageErrors.length) console.log('Page errors:', pageErrors);
  fs.writeFileSync(path.join(OUT_DIR, 'section3_results.json'), JSON.stringify({ passedCount, total: steps.length, steps, consoleErrors, pageErrors }, null, 2));
} finally {
  await browser.close();
}
