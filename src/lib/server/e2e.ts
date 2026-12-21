import { env } from '$env/dynamic/private';

/**
 * Whether this server was started by the browser suites. `/e2e-lean` serves the editor without
 * signing in, so it must not exist anywhere else.
 */
export const e2eEnabled = (): boolean => env.DISTILL_E2E === '1';
