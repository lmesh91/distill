import { execFileSync } from 'node:child_process';
import { programOnPath } from './program.ts';

/** What a report says about where it comes from: the commit, if this is built from a repository. Only for the build. */
export function distillVersion(where: 'web' | 'desktop'): string {
	try {
		const commit = execFileSync(programOnPath('git'), ['rev-parse', '--short', 'HEAD'], {
			encoding: 'utf8',
			stdio: ['ignore', 'pipe', 'ignore']
		});
		return `${where} ${commit.trim()}`;
	} catch {
		return `${where}, version not known`;
	}
}
