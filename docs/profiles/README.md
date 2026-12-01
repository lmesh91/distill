# Profile statistics (#35)

This branch builds on the account/profile pages (#203 and #202) and first-solve score recording
(#205). It is based on main `3284a82`; those existing PR commits are merged rather than duplicated.

The profile shows completion out of published levels, in-progress levels, total proof checks,
average attempts per solved level, and the first-solve attempts/time for each completed level.
Unpublished levels are omitted consistently from the profile totals and completed-level table.

`getProfileStats` scopes every progress/history query to the signed-in user. Attempt histories
are loaded only for published completed levels missing a first-solve count or start time. The
query projects dates, level ids, and acceptance, never submitted proof source or personal data.

Stored first-solve scores take precedence. For older progress, history is usable only when its
first acceptance matches the stored completion timestamp. Attempts up to that timestamp count;
later checks cannot inflate the score. When the start timestamp is missing, the first attempt
provides the elapsed-time fallback specified in `docs/scoring/README.md`. Missing history remains
unknown, shown as an em dash. Reading a profile does not update progress records.

Proof-length scoring still needs the Lean token-count/storage work in #116/#117. This branch
shows the available first-solve metrics and does not invent token counts or a combined score.

## Verification

```sh
node tests/lib/server/profileStats.test.ts
node src/lib/server/attempts.test.ts
node tests/lib/levels/score.test.ts
npm run check
npm run build
```

Manually sign in, open the avatar menu and choose Profile (or visit `/app/profile`). Compare the
counts and per-level scores with your completed levels, recheck a solved level, and confirm its
first-solve score stays fixed. Check an account with no progress and an older completion whose
history is available. Unknown scores should remain blank when no matching history exists.
