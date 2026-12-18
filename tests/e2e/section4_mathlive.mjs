import { chromium } from '/tmp/pw-runner/node_modules/playwright-core/index.mjs';
import fs from 'node:fs';
import path from 'node:path';

const BASE_URL = 'http://127.0.0.2:5179/app/lean';
const OUT_DIR = '/home/spark/distill-bidirectional/artifacts/browser-evidence';
fs.mkdirSync(OUT_DIR, { recursive: true });

const results = {
  section4_mathlive: { passed: false, checks: [] },
  consoleErrors: [],
  pageErrors: []
};

function record(name, ok, detail = '') {
  results.section4_mathlive.checks.push({ name, ok, detail });
  console.log(`[${ok ? 'PASS' : 'FAIL'}] ${name}${detail ? ' — ' + detail : ''}`);
}

const browser = await chromium.launch({
  executablePath: '/usr/bin/chromium',
  headless: true,
  args: ['--no-sandbox', '--disable-setuid-sandbox']
});

try {
  const context = await browser.newContext({ viewport: { width: 1400, height: 900 } });
  const page = await context.newPage();

  page.on('console', (msg) => {
    if (msg.type() === 'error') results.consoleErrors.push(msg.text());
  });
  page.on('pageerror', (err) => {
    results.pageErrors.push(err.message);
  });

  await page.goto(BASE_URL, { waitUntil: 'networkidle' });
  await page.waitForTimeout(2500);

  // Ensure English mode is active
  const englishTab = page.getByRole('tab', { name: /English/i }).or(page.getByRole('button', { name: /^English$/i })).first();
  if (await englishTab.count()) {
    await englishTab.click();
    await page.waitForTimeout(500);
  }

  await page.screenshot({ path: path.join(OUT_DIR, '01_initial_english_mode.png'), fullPage: true });

  // Verify zero raw Lean `sorry` jargon appears on screen in English-only mode
  const bodyText = (await page.locator('.proof-pane, .context-pane, .diagnostics-pane').allInnerTexts()).join('\n');
  const hasRawSorry = /\bsorry\b/i.test(bodyText);
  record('Zero Lean sorry jargon visible in English-only mode', !hasRawSorry, hasRawSorry ? 'found sorry in main text' : 'clean');

  // Verify zero separate preview box exists anywhere
  const previewCount = await page.locator('.math-preview, [data-testid="math-preview"]').count();
  record('Zero separate math preview underneath', previewCount === 0, `found=${previewCount}`);

  // Find a rich math input (either step input or open composer)
  let editorSurface = page.locator('.rich-math-surface').first();
  if (!(await editorSurface.count())) {
    const newDeclBtn = page.getByRole('button', { name: /Add|New|Theorem|Lemma|Statement/i }).first();
    if (await newDeclBtn.count()) {
      await newDeclBtn.click();
      await page.waitForTimeout(400);
    }
    editorSurface = page.locator('.rich-math-surface').first();
  }

  const hasSurface = (await editorSurface.count()) > 0;
  record('Inline rich-math editing surface present', hasSurface);

  if (hasSurface) {
    // Click into the first text span inside the rich math surface
    const firstText = editorSurface;
    await firstText.click();
    await page.waitForTimeout(200);

    // Type: "Suppose " then "$" to open inline <math-field>, then "x\in A\cap B", ArrowRight out, then ", then " then "$" then "x\in A", ArrowRight out, then "."
    await page.keyboard.type('Suppose ');
    await page.keyboard.type('$');
    await page.waitForTimeout(300);

    let mfCount = await editorSurface.locator('math-field').count();
    record('Typing $ creates inline <math-field>', mfCount >= 1, `math-field count=${mfCount}`);

    // Type math inside first math-field
    await page.keyboard.type('x\\in A\\cap B');
    await page.waitForTimeout(250);

    // Exit first math-field with ArrowRight
    await page.keyboard.press('ArrowRight');
    await page.waitForTimeout(200);
    await page.keyboard.type(', so ');
    await page.keyboard.type('$');
    await page.waitForTimeout(300);

    mfCount = await editorSurface.locator('math-field').count();
    record('Multiple independent inline <math-field> expressions in one sentence', mfCount >= 2, `math-field count=${mfCount}`);

    await page.keyboard.type('x\\in A');
    await page.waitForTimeout(250);
    await page.keyboard.press('ArrowRight');
    await page.waitForTimeout(200);
    await page.keyboard.type('.');
    await page.waitForTimeout(300);

    await page.screenshot({ path: path.join(OUT_DIR, '02_mathlive_two_expressions.png'), fullPage: true });

    // Read serialized value of first math-field before interior edit
    const mf0Before = await editorSurface.locator('math-field').nth(0).evaluate((el) => el.value || el.getValue?.() || '');
    const mf1Before = await editorSurface.locator('math-field').nth(1).evaluate((el) => el.value || el.getValue?.() || '');
    record('First and second <math-field> hold typeset LaTeX', mf0Before.includes('in') && mf1Before.includes('in'), `mf0="${mf0Before}", mf1="${mf1Before}"`);

    // Click directly inside the first <math-field> to edit its interior (add \cup C)
    const mf0 = editorSurface.locator('math-field').nth(0);
    const box = await mf0.boundingBox();
    if (box) {
      await page.mouse.click(box.x + box.width * 0.85, box.y + box.height * 0.5);
      await page.waitForTimeout(250);
      await page.keyboard.type('\\cup C');
      await page.waitForTimeout(250);
    }

    const mf0After = await mf0.evaluate((el) => el.value || el.getValue?.() || '');
    record('Click inside first <math-field> edits interior in place', mf0After.includes('cup') && mf0After.includes('C'), `mf0After="${mf0After}"`);

    // Now click the trailing prose span and continue typing at the end
    const lastProse = editorSurface;
    await lastProse.click();
    await page.waitForTimeout(200);
    await page.keyboard.press('End');
    await page.keyboard.type(' Indeed!');
    await page.waitForTimeout(300);

    await page.screenshot({ path: path.join(OUT_DIR, '03_mathlive_after_interior_edit.png'), fullPage: true });

    const finalProse = await editorSurface.innerText();
    record('Continue typing at end of sentence after interior math edit', finalProse.includes('Indeed!'), `prose="${finalProse.replace(/\n/g, ' ')}"`);

    // Also test clicking the + math / symbol palette button
    const symbolBtn = editorSurface.locator('..').locator('button[aria-label*="math"], button[title*="math"], button:has-text("∈"), button:has-text("+ math")').first();
    if (await symbolBtn.count()) {
      await symbolBtn.click();
      await page.waitForTimeout(250);
      await page.screenshot({ path: path.join(OUT_DIR, '04_mathlive_symbol_palette.png'), fullPage: true });
      record('Subtle symbol/math helper button accessible without LaTeX knowledge', true);
    } else {
      record('Subtle symbol/math helper button accessible without LaTeX knowledge', false, 'button not found');
    }
  }

  results.section4_mathlive.passed = results.section4_mathlive.checks.every((c) => c.ok);
  console.log('\n=== SUMMARY ===');
  console.log(JSON.stringify(results, null, 2));
} finally {
  await browser.close();
}
