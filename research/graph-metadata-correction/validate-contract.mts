// Read-only diagnosis. The continuing coordinator and native driver own adoption.
import fs from 'node:fs';
import { checkProofGraph } from '/home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/coordination.mts';

const root = '/home/lazyinspirit/Projects/s3-young-boundary-recovery-lean';
const state = JSON.parse(fs.readFileSync(`${root}/state.json`, 'utf8'));
const correction = JSON.parse(fs.readFileSync(`${root}/evidence/final-graph-metadata-correction.json`, 'utf8'));
const candidatePath = process.argv[2];
let candidate;
if (candidatePath) {
  candidate = JSON.parse(fs.readFileSync(candidatePath, 'utf8'));
} else {
  const report = JSON.parse(fs.readFileSync(`${root}/${correction.rejected_report}`, 'utf8'));
  candidate = structuredClone(report.answer);
  for (const route of candidate.routes) {
    const item = state.plan.items.find((item: { id: string }) => item.id === route.id);
    route.deps = route.deps.filter((id: string) => item.deps.includes(id));
  }
}
checkProofGraph(state, candidate, true);
console.log(candidatePath
  ? 'Returned candidate passes the native final graph contract. No state or credit changed.'
  : 'Native read-only contract validation passed after restricting route edges to current scheduled direct deps. No state, proof, report or credit was changed. Coordinator must return its own corrected graph.');
