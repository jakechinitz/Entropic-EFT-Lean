#!/usr/bin/env python3
"""Angular rule as part of the second commitment: manuscript update of 2026-12-13.

Full paper: the second commitment gains one sentence (a history has one weight, the trace of the angular
transfer of its bonds, and one full turn of that transfer is the bond state). Section 23, the closure-status
table, H.9a, H.10, Appendix Q (opening, Q.10, Q.11, Q.11b, Q.12, Q.13) and J.12 are brought into agreement.
Compact paper and Microstructure CDT paper: the matching statements. Abstracts are not touched.
Every source is copied to its paper's previous-versions location before it is edited, and each replacement
must match exactly once.

  python "02 Research/Angular rule commitment 2026-12-13/apply_angular_commitment.py" --dry-run
  python "02 Research/Angular rule commitment 2026-12-13/apply_angular_commitment.py"
  python "02 Research/Angular rule commitment 2026-12-13/apply_angular_commitment.py" --from-backups
"""
from pathlib import Path
import argparse, hashlib, json

HERE = Path(__file__).resolve().parent
STAMP, LABEL = '20261213', 'pre_angular_commitment'
FROM_BACKUPS = False


def sha(b):
    return hashlib.sha256(b).hexdigest()


class Doc:
    def __init__(self, path, backup):
        self.path, self.backup = path, backup
        self.original = (backup if FROM_BACKUPS else path).read_bytes()
        self.text = self.original.decode('utf-8')
        self.crlf = '\r\n' in self.text
        self.notes = []

    def sub(self, old, new, note):
        if self.crlf:
            old, new = old.replace('\n', '\r\n'), new.replace('\n', '\r\n')
        n = self.text.count(old)
        if n != 1:
            raise SystemExit(f'{self.path.name}: expected one match for "{note}", found {n}')
        self.text = self.text.replace(old, new)
        self.notes.append(note)

    def after(self, anchor, new, note):
        self.sub(anchor, anchor + new, note)


# ------------------------------------------------------------------------------------------------ full paper
P5 = r"""\paragraph{Flat subdivision and the fixed-length host.}
Let each wedge act on a half-bond by an operator that depends only on
its angle. Port-number conservation and the exchange of the two
occupations make it a positive scalar \(k(\theta)\). The semigroup law
is \(k(\theta_1)k(\theta_2)=k(\theta_1+\theta_2)\), the full-turn
equality is \(2k(2\pi)=1\), and continuity gives \(k=e^{-b\theta}\) with
\[
b=\frac{\ln2}{2\pi},\qquad K_h(2\pi)=\rho_h .
\]
In a regulator with free edge lengths these two properties are equivalent
to invariance of the weight under subdivision of flat regions. A point
inserted inside a flat four-simplex splits the wedge of each old triangle
into two wedges in any ratio, which tests the semigroup law. Each new
triangle is interior and flat, with wedge angles summing to \(2\pi\),
which tests the full-turn equality. For another amplitude \(b'\), the
one-to-five and two-to-four moves of a flat geometry change \(\ln W\) by
\((\ln2-2\pi b')\sum N_h\) over the new interior hinges. On random flat
geometries the computed change is below \(2\times10^{-14}\) at \(b'=b\)
and matches that expression at \(b'=b/2\) and \(3b/2\). Flat scaffolding
therefore carries no weight. The same refinements exclude a factor per
vertex. Two \((4,1)\) simplices joined at their spatial tetrahedron form
a flat double pyramid. Inserting the centroid of that tetrahedron, a
second interior point, and then a point of an internal spatial triangle
adds \((1,6,17.0097)\), \((1,6,17.4343)\) and \((1,8,18.8133)\) vertices,
\((4,1)\) simplices and spatial-triangle units of interior hinge area. A
change \(X\Delta V+u\Delta P+z\Delta A\) of \(\ln W\) vanishes on all
three only for \(X=u=z=0\).

The fixed-length host of Q.11b contains no flat hinge. Its spatial wedge
angles are \(0.38976\) and \(1.49166\), its mixed wedge angles are
\(1.06926\), \(1.23978\) and \(1.54887\), and every combination of them
about one triangle differs from a full turn by more than \(0.022\).
Sewing constrains the hinge weight there. Let \(W(t)\) be the complete
weight of a hinge of fixed area at total wedge angle \(t\), and let
\(W(s+t)\) be a finite sum of products of a function of \(s\) and a
function of \(t\), as for a contraction over a cut of bounded dimension.
If \(W(t)=Ce^{-bt}\) on an open interval of angles, then
\(W(t)=Ce^{-bt}\) for every \(t>0\). The ratio \(F=W/Ce^{-bt}-1\) is a
sum of some number \(d\) of such products, so on an arithmetic grid
\(t_n\) the matrix \(F(t_{n+d-i+j})\), \(0\le i,j\le d\), has rank at
most \(d\). When \(F\) vanishes at \(t_n,\ldots,t_{n+d-1}\) this matrix is
triangular with \(F(t_{n+d})\) on its diagonal, so \(F(t_{n+d})=0\), and
a fine grid carries the zero from the interval to every angle. A factor
\(\exp[(X/2)\varphi(|2\pi-t|)]\) with \(\varphi=0\) below \(0.005\) and
\(\varphi=1\) above \(0.020\) agrees with the rule near the flat turn and
has rank above every \(d\) for \(X\ne0\). A constant factor \(e^{X/2}\)
on a mixed hinge is excluded when its weights at hinge orders three, six
and nine are the traces of the first three powers of one positive
eight-state transfer: equal power sums
\(\sum_iy_i=\sum_iy_i^2=\sum_iy_i^3=8e^{X/2}\) give
\(\sum_iy_i(y_i-1)^2=0\), every \(y_i=1\), and \(X=0\). A positive
factor \(D(g)\) on spatial slices, entering the slab transfer of Q.11b
as \(D\widetilde TD\), preserves sewing and two-step positivity for
every \(D\). The factor \(D=\exp\{X[3V-N_3-10]/6\}\) on a slice with
\(V\) vertices and \(N_3\) tetrahedra equals one on the boundary of a
four-simplex and on its stellar subdivision, and it multiplies the
relative weight of two two-step histories with middle slices
\((V,N_3)=(11,27)\) and \((10,27)\) by \(e^{X}\). Sewing and positivity
leave slice factors free, and the single weight of the second commitment
sets \(D=1\). The grid step, the rank bound, the vertex and trace tests,
and the slice identities are kernel checked in
\path{Entropic/Extensions20261213/AngularSewing.lean},
\path{Entropic/Extensions20261213/VertexProbe.lean} and
\path{Entropic/Extensions20261213/SingleWeight.lean}.
The dependence of the"""

P5_OLD = r"""\paragraph{Flat subdivision fixes the angular rule.}
Let each wedge act on a half-bond by an operator that depends only on
its angle. Port-number conservation and the exchange of the two
occupations make it a positive scalar \(k(\theta)\). Require that the
weight of a history is unchanged when a flat region of the regulator is
subdivided. A point inserted inside a flat four-simplex splits the
wedge of each old triangle into two wedges in any ratio, so
\(k(\theta_1)k(\theta_2)=k(\theta_1+\theta_2)\) and continuity gives
\(k=e^{-b\theta}\). Each new triangle is interior and flat, with wedge
angles summing to \(2\pi\), so \(2e^{-2\pi b}=1\):
\[
b=\frac{\ln2}{2\pi},\qquad K_h(2\pi)=\rho_h .
\]
For another amplitude \(b'\), the one-to-five and two-to-four moves of
a flat geometry change \(\ln W\) by \((\ln2-2\pi b')\sum N_h\) over the
new interior hinges. On random flat geometries the computed change is
below \(2\times10^{-14}\) at \(b'=b\) and matches that expression at
\(b'=b/2\) and \(3b/2\). The full-turn normalization is thus the
condition that flat scaffolding carries no weight. The dependence of the"""


def edit_full(d):
    d.after("Second, spacetime geometry and that capacity structure are the same substrate seen at different scales, so that in the weak field gravity is the fractional deficit of locally available capacity.",
            " A history of the substrate has one weight, the trace of the angular transfer carried by its entanglement bonds, and one full turn of that transfer is the state of the bond (Appendix~Q.11).",
            'Section 1.1: second commitment, added sentence')
    d.sub("It also proves that the\npresent capacity premises leave the geometric gluing tensor and measure\nunderdetermined. The coherent angular and count construction of\nSection~23.1 specifies additional local geometric data. Its physical\nconstraint space and nonperturbative Einstein-phase selection remain\nthe tests of that candidate.",
          "It also proves that the\ncapacity premises taken alone leave the geometric gluing tensor and measure\nfree. The second commitment fixes the Euclidean weight of a history as\nthe bond trace of Section~23.1. Its physical\nconstraint space and nonperturbative Einstein-phase selection remain\nthe tests of that weight.",
          'Section 23: status of the gluing tensor and measure')
    d.sub("The full-turn rule follows from invariance of the weight under\nsubdivision of flat regions of the regulator (Q.11). Its physical",
          "The full-turn rule is the second commitment for one bond. In a regulator\nwith free edge lengths it is equivalent, with the semigroup law, to\ninvariance of the weight under subdivision of flat regions (Q.11). Its physical",
          'Section 23.1: origin of the full-turn rule')
    d.sub("The host measure, relabeling quotient, and volume prescription\nremain explicit choices (Q.11b and J.12).",
          "By the second commitment this weight is the weight of the history. The\nrelabeling quotient counts each history once, and the volume\nprescription remains an explicit choice (Q.11b and J.12).",
          'Section 23.1: host measure')
    d.sub(r"Integer bundles select \(\alpha=7\). Host measure, volume treatment, and phase remain declared data.",
          r"Integer bundles select \(\alpha=7\). The second commitment fixes the weight; volume treatment and phase remain declared data.",
          'Section 26 table: connected covariant history weight')
    d.sub("selected-branch Einstein theorem closed; host selection underdetermined &",
          "selected-branch Einstein theorem closed; host weight fixed by the second commitment &",
          'Section 26 table: microstructure Hamiltonian, status')
    d.sub("while a unique geometric gluing tensor is excluded as a consequence of the present capacity premises;",
          "while a unique geometric gluing tensor is excluded as a consequence of the capacity premises taken alone and the second commitment fixes the Euclidean weight;",
          'Section 26 table: microstructure Hamiltonian, description')
    d.sub("The coherent bond and angular rules of Q.11 provide one explicit set of\nadditional geometric data, with the pair interaction in H.12 and metric\ncount dynamics in N.10--N.12. Selection of those data from the capacity\npremises alone remains unproved; their physical phase and constrained\nstate space are separate tests.",
          "The coherent bond of Q.11 and the angular weight fixed by the second\ncommitment provide the geometric data, with the pair interaction in H.12\nand metric count dynamics in N.10--N.12. The capacity premises taken alone\nleave those data free; their physical phase and constrained\nstate space are separate tests.",
          'H.9a: closure status')
    d.sub("The underdetermination theorem below shows\nthat the present premises do not yet define \\(\\mu_{\\rm native}\\), so this\ncondition is not presently a well-posed derived calculation.  An",
          "The underdetermination theorem below shows\nthat the capacity premises taken alone do not define \\(\\mu_{\\rm native}\\).\nWith the Euclidean weight of the second commitment and a fixed configuration\nspace, this condition is a numerical question (Appendix~J).  An",
          'H.10: native measure')
    d.sub("is excluded.  The perfect-action pullback proves that an\nEinstein-compatible fixed-\\(j=3\\) completion exists; it does not remove this\nselection freedom.  A hosted minimal completion may select that operator and\ninherit \\((H_{\\rm TT})\\) exactly. The coherent completion in Q.11 supplies\nan absolute angular tensor and correlated vacuum; H.12 and N.10--N.12\nsupply a pair parent, metric operator, and ordering. These selected data\ndo not remove the underdetermination theorem. Their local definition\nmakes further tests possible, while a full refinement measure and\npositive physical state space remain necessary for\n\\((H_{\\rm phase})\\).",
          "is excluded for the finite capacity factor taken alone. The perfect-action\npullback proves that an Einstein-compatible fixed-\\(j=3\\) completion exists,\nand a hosted minimal completion may select that operator and inherit\n\\((H_{\\rm TT})\\) exactly. The second commitment supplies the selection of\nthe Euclidean history weight. Geometry and capacity are one substrate, so a\nhistory has one weight, the trace of the bond transfer of Q.11, and the\ngeometric factor of each simplex is the simplex tensor of Q.11b. A factor\n\\(\\exp[\\lambda\\sum_hf(L_*^2\\mathcal R_h)]\\) is a second weight and has\n\\(\\lambda=0\\). Q.11 bounds the freedom inside this selection: a correction\nto the hinge weight that passes through a cut of bounded dimension and\nvanishes near the flat turn vanishes at every angle. H.12 and\nN.10--N.12 supply a pair parent, metric operator, and ordering. The\nLorentzian continuation of the selected weight, a full refinement measure,\nand a positive physical state space remain necessary for\n\\((H_{\\rm phase})\\).",
          'H.10: end of the underdetermination theorem')
    d.sub("The host itself remains underdetermined: the current premises leave\n\\(\\mathcal G_v\\) and its geometric measure as selected data. A new geometric\nprinciple must fix both before \\((H_{\\rm phase})\\) becomes a well-posed derived\ntheorem about the nonperturbative measure.",
          "The capacity premises taken alone leave \\(\\mathcal G_v\\) and its geometric\nmeasure free. The second commitment fixes the Euclidean weight of a history\nas its bond trace (Q.11b). A geometric principle must fix the\nconfiguration space on which that weight acts before \\((H_{\\rm phase})\\)\nbecomes a well-posed derived theorem about the nonperturbative measure.",
          'H.10: host status before the candidate selection principle')
    d.sub("The host-underdetermination theorem shows that the capacity premises do not uniquely fix these geometric tensors or their measure.",
          "The host-underdetermination theorem shows that the capacity premises taken alone do not uniquely fix these geometric tensors or their measure, and the second commitment fixes the Euclidean weight of a history.",
          'Appendix Q opening')
    d.sub("It also proves the\ncomplementary underdetermination result: because the selected host supplies \\(\\mathcal G_v\\)\nindependently, the finite capacity premises cannot determine its geometric\nmeasure or nonperturbative phase.",
          "It also proves the\ncomplementary underdetermination result: the finite capacity premises taken\nalone cannot determine the geometric factor \\(\\mathcal G_v\\), its\nmeasure or its nonperturbative phase. The second commitment fixes the\nEuclidean weight (Q.11b).",
          'Q.10: underdetermination result')
    d.sub("The half-bond state is \\(\\rho_h=I_2/2\\). Specify a positive continuous\nangular semigroup whose unnormalized full-turn transfer equals this state:",
          "The half-bond state is \\(\\rho_h=I_2/2\\). By the second commitment the\nunnormalized transfer through a full turn about a hinge equals this state.\nFor a positive continuous angular semigroup,",
          'Q.11: absolute angular transfer')
    d.sub(P5_OLD, P5, 'Q.11: flat subdivision and the fixed-length host')
    d.sub("Specify the geometric counting measure by summing compatible causal\ntriangulations with their relabeling quotient and no additional\ngeometric weight:",
          "By the second commitment \\(W(\\mathcal T)\\) is the whole weight of a\nhistory, and the sum over compatible causal triangulations counts each\nrelabeling class once:",
          'Q.11b: causal history sum')
    d.sub("The Einstein/ADM continuation, covariant host measure, and inverse\ncochain metric are specified completion data.",
          "The Einstein/ADM continuation, the volume treatment of the covariant\nhost, and the inverse cochain metric are specified completion data.",
          'Q.12: completion data')
    d.sub(r"\item[Unique geometric host from capacity premises.] \textbf{Excluded}; \(\mathcal G_v\) and its measure are independent host data.",
          r"\item[Unique geometric host from capacity premises.] \textbf{Excluded} for the capacity premises taken alone. The second commitment fixes the Euclidean weight of a history as its bond trace; the configuration space, volume treatment, and Lorentzian continuation are host data.",
          'Q.13 ledger: geometric host')
    d.sub("On the host the angular rule therefore supplies one number,\n\\(\\Delta=0.326\\), with \\(d\\Delta/d\\ln b'=-1.06\\). A term",
          "On the host the angular rule therefore supplies one number,\n\\(\\Delta=0.326\\), with \\(d\\Delta/d\\ln b'=-1.06\\). No hinge of this\nhost is flat (Q.11), so flat subdivision acts in the free-length\nregulator and the rule enters the host through \\(S_{41}\\) and\n\\(S_{32}\\). With the hinge traces retained and free coefficients\n\\(c_{41}\\) and \\(c_{32}\\) on \\(N_{41}\\) and \\(N_{32}\\), the vanishing of\n\\(\\ln W/(N_{41}+N_{32})\\) on closed histories whose mean\nchannel-weighted deficit tends to zero gives\n\\(c_{41}=(4-S_{41})\\ln2\\) and \\(c_{32}=(6-S_{32})\\ln2\\). Chains of spatial slices built from joins of two\n12-gons and of two 16-gons, with inserted \\((2,8)\\) moves, supply two\nsuch sequences, with limiting \\(N_{32}/N_{41}=0.8198\\) and \\(0.7123\\).\nThe algebra of this count form is kernel checked in\n\\path{Entropic/Extensions20261213/SingleWeight.lean}.\nA term",
          'J.12: no flat hinge and the count form of the normalization')


# --------------------------------------------------------------------------------------------- compact paper
def edit_compact(d):
    d.after(r"\item \textbf{Information--geometry equivalence.} Geometry is the continuum description of that substrate; in the weak field the potential is the fractional deficit of available capacity.",
            " A history has one weight, the trace of the angular transfer carried by its entanglement bonds, and one full turn of that transfer is the state of the bond.",
            'Section 1: second input, added sentence')
    d.sub("Its spatial completion adds a coherent bond state, absolute angular transfer, event-to-volume calibration,",
          "Its spatial completion adds a coherent bond state, a continuous angular semigroup, event-to-volume calibration,",
          'Section 1: what the spatial completion adds')
    d.sub("The capacity premises fix neither a unique gluing tensor nor a geometric measure. Absolute angular transfer, normalized connected patches, and metric-dependent reconnection amplitudes define concrete extensions.",
          "The capacity premises taken alone fix neither a unique gluing tensor nor a geometric measure. The second input fixes the Euclidean weight of a history as its bond trace. Normalized connected patches and metric-dependent reconnection amplitudes define concrete extensions.",
          'Section 14.1: gluing tensor and measure')
    d.sub("An absolute angular-transfer rule supplies the curvature\nnormalization:",
          "By the second input one full turn of the angular transfer is the\nhalf-bond state, which supplies the curvature normalization:",
          'Section 14.2: angular transfer')
    d.sub("The full-turn normalization is microscopic action data.",
          "The full-turn normalization is the second input applied to one bond.",
          'Section 14.2: full-turn normalization')
    d.sub("The host counting prescription is\n",
          "With \\(W(\\mathcal T)\\) the whole weight of a history, the host sum is\n",
          'Section 14: host sum')
    d.sub("The state and angular rule are physical inputs.",
          "The bond state is a physical input, and the full-turn normalization is the second input applied to one bond.",
          'Status table: coherent bonds and angular action')


# ------------------------------------------------------------------------------------------------- CDT paper
def edit_cdt_01(d):
    d.sub("faithful renewal of the replaceable capacity factor, and the selected marked charged generator. The electron provides the dimensional anchor.",
          "faithful renewal of the replaceable capacity factor, the selected marked charged generator, and the single weight of a history, the trace of the angular transfer of its bonds with one full turn equal to the bond state. The electron provides the dimensional anchor.",
          'Chapter 1: inherited commitments')
    d.sub("The continuation supplies a coherent global bond state, an absolute angular-transfer rule, a paired-cell volume calibration, and connected geometric interface maps.",
          "The continuation supplies a coherent global bond state, a paired-cell volume calibration, and connected geometric interface maps.",
          'Chapter 1: what the continuation supplies')


def edit_cdt_02(d):
    d.sub(r"Select a physical angular generator $K_B$ by the \emph{absolute} full-turn condition",
          r"The second commitment of the main manuscript fixes the physical angular generator $K_B$ by the \emph{absolute} full-turn condition",
          'Chapter 2: absolute angular transfer')


def edit_cdt_07(d):
    d.sub("H.10 & Perfect-action embeddings, Einstein TT witness, geometric underdetermination. &",
          "H.10 & Perfect-action embeddings, Einstein TT witness, underdetermination by the capacity premises alone. &",
          'Chapter 7: comparison table, H.10 row')


def main():
    global FROM_BACKUPS
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--dry-run', action='store_true')
    ap.add_argument('--from-backups', action='store_true')
    ap.add_argument('--root', type=Path, default=HERE.parents[1])
    a = ap.parse_args()
    FROM_BACKUPS = a.from_backups
    cur = a.root / '01 Current Papers'
    full = cur / 'Full'
    comp = cur / 'Compact'
    cdt = cur / 'Microstructure CDT'
    cdt_bak = cdt / 'Previous PDFs' / f'{STAMP}_{LABEL}_sources' / 'chapters'
    jobs = [
        (full / 'Entropic Scalar EFT.tex', full / 'Previous Versions' / f'Entropic Scalar EFT_{STAMP}_{LABEL}.tex', edit_full),
        (comp / 'Entropic Scalar EFT Compact.tex', comp / 'Previous Versions' / f'Entropic Scalar EFT Compact_{STAMP}_{LABEL}.tex', edit_compact),
        (cdt / 'chapters' / '01_capacity.tex', cdt_bak / '01_capacity.tex', edit_cdt_01),
        (cdt / 'chapters' / '02_bonds_scale.tex', cdt_bak / '02_bonds_scale.tex', edit_cdt_02),
        (cdt / 'chapters' / '07_comparison.tex', cdt_bak / '07_comparison.tex', edit_cdt_07),
    ]
    docs = []
    for path, backup, fn in jobs:
        d = Doc(path, backup)
        fn(d)
        docs.append(d)
        print(f'{path.relative_to(a.root)}: {len(d.notes)} replacements, {len(d.original)} -> {len(d.text.encode("utf-8"))} bytes')
    if a.dry_run:
        print('dry run: nothing written')
        return
    record = {'label': f'{STAMP}_{LABEL}', 'script_sha256': sha(Path(__file__).read_bytes()), 'files': []}
    for d in docs:
        if not FROM_BACKUPS:
            d.backup.parent.mkdir(parents=True, exist_ok=True)
            if d.backup.exists():
                if d.backup.read_bytes() != d.original:
                    raise SystemExit(f'backup exists with different bytes: {d.backup}')
            else:
                with d.backup.open('xb') as f:
                    f.write(d.original)
    for d in docs:
        new = d.text.encode('utf-8')
        d.path.write_bytes(new)
        record['files'].append({'path': str(d.path.relative_to(a.root)), 'backup': str(d.backup.relative_to(a.root)),
                                'sha256_before': sha(d.original), 'sha256_after': sha(new), 'changes': d.notes})
    (HERE / 'change_record.json').write_text(json.dumps(record, indent=1), encoding='utf-8')
    print('written; change_record.json saved')


if __name__ == '__main__':
    main()
