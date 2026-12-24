module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreStationEmit
import Mathlib.Tactic

/-! Obtain costed station addresses directly from the resident shared search line. The payload requests and terminal header account for every new row. -/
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
local notation "keys_" => (orders b.point xs)
local notation "samples_" => (emit id b.point none (refs xs))

structure Circuit (h k : Storage) (id : Plan.Map) (ss : Sites table a b)
    (rev : Opposite (K:=K) tab ss.bands) (g : ReversePatch.Links.Store) (cost : ℕ) where
  tape : ReversePatch.Tape
  blank : Storage
  visits : ℕ
  allocation : ℕ
  writes : ℕ
  walk : Tour g none tape visits
  line : Spine.Cover ss rev tape
  links : ReversePatch.Links.Valid g tape
  stock : Plan.Stock h id (orders b.point tape) blank allocation
  fill : Plan.Fill blank id (emit id b.point none (refs tape)) k writes
  charge : cost=visits+allocation+writes+8*(tape.length+1)

theorem circuit (h : Storage) (res : Spine.Resident g ss rev) :
    ∃k id cost,Nonempty (Circuit h k id ss rev g cost) := by
  obtain ⟨xs,cv,valid⟩ := res
  have tour := walk valid.chain (fun x m => (valid.live _ x).mpr ⟨m,rfl⟩)
  obtain ⟨id,j,stock⟩ := Plan.stock h (unique valid b.point)
  have live : ∀x∈(emit id b.point none (refs xs)).map Prod.fst,id x∈j.keys := by
    rw [emit_labels]
    exact stock.spec.live
  obtain ⟨k,fill⟩ := Plan.fill live
  exact ⟨k,id,_,⟨⟨xs,j,_,_,_,tour,cv,valid,stock,fill,rfl⟩⟩⟩

theorem Tour.exact (tour : Tour g q xs cost) : cost=4*xs.length+2 := by
  induction tour with
  | stop => rfl
  | advance _ _ _ ih => rw [List.length_cons];omega

theorem Circuit.rows (run : Circuit h k id ss rev g cost) :
    Merger.Physical.Extends h k ∧
    Line k id b.point g (none::refs run.tape) ∧
    (∀x∈none::refs run.tape,addr id b.point x∉h.keys) ∧
    cost=26*ReversePatch.count ss rev+26 ∧ k.keys.card=h.keys.card+ReversePatch.count ss rev+1 := by
  have old := run.stock.spec
  have eq : (emit id b.point none (refs run.tape)).map Prod.fst=orders b.point run.tape :=
    emit_labels ..
  have slots := run.fill.loaded (by rw [eq];exact unique run.links _)
    (by rw [eq];exact old.inj)
  refine ⟨?_,held slots run.links.chain,fun x mx => old.away _ (List.mem_map_of_mem mx),?_,?_⟩
  · intro i row mem
    have live := Finmap.mem_of_lookup_eq_some mem
    refine (run.fill.unchanged ?_).trans ((old.old _ live).trans mem)
    rw [eq]
    exact fun _ m e => old.away _ m (e ▸ live)
  · rw [run.charge,run.walk.exact,run.stock.ticks,run.fill.ticks]
    have len := congrArg List.length eq
    simp only [List.length_map,orders,List.length_cons,refs] at len ⊢
    have := run.line.length
    omega
  rw [run.fill.keys,old.size]
  simp only [orders,List.length_map,List.length_cons,refs,run.line.length,Nat.add_assoc]

end Axis

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
