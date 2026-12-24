module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackStart
import Mathlib.Tactic

/-! Start after the header and stop at the header itself. The cycle read by the machine now has strictly increasing abscissae, including the terminal station. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Axis
open Historical GuardIndex ReversePatch ReversePatch.Links
variable {S V : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {tab : CandidateTable V}
  {a b z : SiteEnd S V G} {ss : Sites table a b}
  {rev : Opposite (K:=K) tab ss.bands}
  {g : ReversePatch.Links.Store} {xs : ReversePatch.Tape} {q r : Ref}
  {id : Plan.Map} {tip : Point} {cost : ℕ}

variable {j u : Storage} {n : ℕ}

def item (id : Plan.Map) (tip : Point) (r : Ref) : HullScan.Row := (addr id tip r,r.getD tip)
def queue (id : Plan.Map) (tip : Point) (xs : ReversePatch.Tape) :=
  (refs xs++[none]).map (item id tip)

theorem issued {ns rs : List Ref} (line : Line h id tip g ns)
    (sub : rs++[none]⊆ns) (path : (rs++[none]).IsChain (Edge g))
    (nd : ((rs++[none]).map (addr id tip)).Nodup) :
    Backlink.Stream h (addr id tip none) ((rs++[none]).map (item id tip)) := by
  induction rs with
  | nil =>
    exact .cons (line.samples _ (sub List.mem_cons_self)) (by simp [item]) .nil
  | cons r rs ih =>
    have rest : (rs++[none]).IsChain (Edge g) := List.IsChain.tail path
    have unique := (List.nodup_cons.mp nd)
    have ne : addr id tip r ≠ addr id tip none := fun e =>
      unique.1 (e ▸ List.mem_map_of_mem (by simp))
    refine .cons (line.samples _ (sub List.mem_cons_self)) ?_
      (ih (fun _ m => sub (.tail _ m)) rest unique.2)
    simp only [item,ne,↓reduceIte]
    rw [line.next _ (sub List.mem_cons_self)]
    cases rs <;> rw [(List.isChain_cons_cons.mp path).1.1] <;> rfl

theorem ordered_queue (line : Spine.Line a.point b.point xs) (id : Plan.Map) :
    (queue id b.point xs).Pairwise (fun x y => x.2.1<y.2.1) := by
  rw [queue,List.map_append,List.pairwise_append]
  refine ⟨?_,by simp,?_⟩
  · rw [refs,List.pairwise_map,List.pairwise_map]
    exact line.sorted
  intro x mx y my
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp mx
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
  obtain rfl := List.mem_singleton.mp my
  have bnd := line.bounds me
  exact bnd.2.1.trans_le bnd.2.2

theorem Circuit.jobs (run : Circuit h k id ss rev g cost) :
    Backlink.Jobs h k (addr id b.point none) (queue id b.point run.tape) ∧
      read k (addr id b.point none) 2=some (Backlink.first (queue id b.point run.tape)) := by
  obtain ⟨_,line,away,_⟩ := run.rows
  have rot : (refs run.tape++[none]).Perm (none::refs run.tape) := List.perm_append_comm
  have nd : ((refs run.tape++[none]).map (addr id b.point)).Nodup := by
    rw [(rot.map _).nodup_iff,addr,←List.map_map]
    exact (unique run.links _).map_on run.stock.spec.inj
  have chain : (none::(refs run.tape++[none])).IsChain (Edge g) := run.links.chain
  have intro_ : read k (addr id b.point none) 2=some (Backlink.first (queue id b.point run.tape)) := by
    rw [line.next _ List.mem_cons_self,queue]
    cases e : refs run.tape with
    | nil =>
      rw [e] at chain
      rw [(List.isChain_cons_cons.mp chain).1.1];rfl
    | cons x xs =>
      rw [e] at chain
      rw [(List.isChain_cons_cons.mp chain).1.1];rfl
  refine ⟨⟨issued line (fun _ m => rot.mem_iff.mp m) (List.IsChain.tail chain) nd,
    ordered_queue run.line.1 id,?_,?_⟩,intro_⟩
  · rw [queue,List.map_map];exact nd
  intro x mx
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mx
  exact away _ (rot.mem_iff.mp m)

end Axis

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
