module

public import DCH.Merger.Machine.ReplacePatchBudget
public import DCH.Merger.Machine.ScanRetainedPatch
import Mathlib.Tactic

/-! Publish the same forward tape whose paired reverse execution is covered by the bridge potential. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry phaseWork csp : ℕ}

theorem SplicePost.taped_budget (post : SplicePost was t I d p L root l r A B es xs slots)
    (ex : exclusive I) (legal : LegalReplace I d p L)
    {arr : ColumnArray (UpperChain (discretize T G))} {back : ColumnArray (UpperChain T)} {limit}
    {leftAnchor rightAnchor : Point} (run : part.Taped post.view rv arr back nextTab leftAnchor rightAnchor csp limit)
    (paid : entry+limit≤whole.energy+rv.energy+7*(∑z∈S,(phase S V whole.selected z).credit csp)+
      (∑z∈V,(phase V S (rv.selections.image PointCertificate.origin) z).credit csp)+phaseFee csp L.length) :
    ∃(start stop : SiteEnd S T G) (forward : Sites table start stop) (reverse : Opposite (K:=K) nextTab forward.bands)
      (n phaseWork : ℕ) (patch : ArchivePatch part forward n),
      (∃stream : PhaseStream patch arr phaseWork,PassTape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots ∧
        stream.Second post.view rv back reverse) ∧
      patch.old.Reached leftAnchor rightAnchor ∧ (patch.old.low.point.1<leftAnchor.1 ∧ rightAnchor.1<patch.old.high.point.1) ∧
      PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv reverse entry phaseWork csp := by
  obtain ⟨start,stop,forward,reverse,z,k,patch,stream,tape,second,lo,hi,reached,bracket,
    keep,survived,budget⟩ := run
  refine ⟨start,stop,forward,reverse,z,k,patch,⟨stream,tape,second⟩,reached,bracket,lo,hi,?_,⟨_,_,budget⟩,?_⟩
  · have fixed {x y : SiteEnd S V G} (chain : Sites table x y) : chain.selected⊆S := by
      have one (i : SiteEnd S V G) : selectionsAt i⊆S := by
        cases i with
        | equality => exact Finset.empty_subset _
        | selected z => exact Finset.singleton_subset_iff.mpr (upperVertices_subset _ z.rays.vertex)
      induction chain with
      | done => exact one _
      | step _ _ ih => exact Finset.union_subset (one _) ih
    have sep : Disjoint S V := by cases d;exact ex.symm;exact ex
    intro g q before now sel inn
    rcases Finset.mem_union.mp sel with left|right
    · have mem := fixed whole left
      have other : g≠d := by
        rintro rfl
        exact Finset.disjoint_left.mp sep mem (List.mem_toFinset.mpr before)
      have side : (!g)=d := by cases g <;> cases d <;> simp_all
      rw [side] at inn
      exact Finset.mem_union_left _ (keep q mem left inn)
    · have mem : q∈V := by
        obtain ⟨pt,_,rfl⟩ := Finset.mem_image.mp right
        exact upperVertices_subset _ pt.rays.vertex
      by_cases same : g=d
      · subst g
        exact Finset.mem_union_right _ (survived q (List.mem_toFinset.mpr now) right)
      · have side : g=(!d) := by cases g <;> cases d <;> simp_all
        rw [side] at before
        exact (Finset.disjoint_left.mp sep (List.mem_toFinset.mpr before) mem).elim
  · have charge := PublicationBudget.balanced post.valid legal.shrinking survived budget paid 207 213
    simpa only [post.fresh] using charge

end DCH.Merger.Physical.PaperReplace
