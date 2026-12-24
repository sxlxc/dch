module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedRebuild
import Mathlib.Tactic

/-! Choose all names in the updated certificate, retaining the address of every surviving visible point. The tie-breaking winner may only change at the pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

open PerturbCmp
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {t : Params} {l r : Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point} {o : OwnerRec}
  {root : ℕ} {y : Data}
  {tab : IncidentTable} {i : IncidentRec}

open TieBookWrapper (values delivered winner)
open DCH.JoinDelete.Physical (Directory)
open Filter
variable {u' : Point → ℕ} {p : Point} {d : Directory} {G : Finset Point}
  {pre post xs : List Point} {side flip : Bool}

def Carried (x y : Data) : Prop :=
  ∀ b, ∀ v ∈ x.lane b, ∃ w ∈ y.lane b, w.addr = v.addr ∧ w.point = v.point ∧ w.base = v.base

def Stable (x y : Data) (gone : ℕ) : Prop :=
  ∀ b, ∀ v ∈ x.lane b, v.addr ≠ gone →
    ∃ w ∈ y.lane b, w.addr = v.addr ∧ w.point = v.point ∧ w.base = v.base

theorem Stable.survives {gone : ℕ} (ok : Stable x y gone) : Survives x y gone := by
  intro v m ne
  obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨w,mw,rest⟩ := ok _ _ md ne
  exact ⟨w,inAll mw,rest⟩

theorem still_top (edit : PerturbedEdit I H side p xs J G flip) {q : Point}
    (m : q ∈ I.visible) (ne : q ≠ p) : Tie.leader J G q = Tie.leader I H q ∧ (q ∈ G ↔ q ∈ H) := by
  have same : q ∈ G ↔ q ∈ H := by
    cases edit with
    | replace => exact Tie.retire_other ne
    | flip => exact Tie.prepare_other ne
  obtain ⟨legal,rfl⟩ := ordinaryEdit edit
  exact ⟨Tie.retain_leader legal m ne same,same⟩

theorem on_lane (sources : ∀ b, (y.lane b).map Loc.point = source J G b)
    {q : Point} (m : q ∈ J.visible) :
    ∃ w ∈ y.lane (Tie.leader J G q), w.point = real G (Tie.leader J G q) q := by
  apply List.mem_map.mp
  rw [sources]
  have mem := Tie.leader_mem G (Tie.visible_point m)
  have add {w : TaggedPoint} {vs : List TaggedPoint} (l : Tie.Layer) (m : w ∈ vs) :
      w ∈ CertRefine.PerturbBridge.wrap l vs := by simp [CertRefine.PerturbBridge.wrap,m]
  cases e : Tie.leader J G q
  · rw [e] at mem
    exact add .outer (add .inner (List.mem_map_of_mem mem))
  rw [e] at mem
  exact add .hidden (add .gate (List.mem_map_of_mem mem))

theorem choose_names (old : Logical x I H u) (graph : Graph x root h)
    (edit : PerturbedEdit I H side p xs J G flip) (stable : Stable x y (u p))
    (sources : ∀ b, (y.lane b).map Loc.point = source J G b) :
    ∃ u', Names y J G u' ∧ ∀ q ∈ I.visible, q ≠ p → u' q = u q := by
  obtain ⟨a,b,c,d,e,f,_,_,order⟩ := old.publicOrder
  have unique := graph.simple
  rw [order,List.nodup_append,List.nodup_append] at unique
  have each (q : Point) : ∃ n, (q ∈ I.visible → q ≠ p → n = u q) ∧
      (q ∈ J.visible → ∃ w ∈ y.lane (Tie.leader J G q),
        w.point = real G (Tie.leader J G q) q ∧ w.addr = n) := by
    by_cases seen : q ∈ I.visible ∧ q ≠ p
    · obtain ⟨v,m,pt,addr⟩ := old.names q seen.1
      have ne : v.addr ≠ u p := fun eq =>
        seen.2 (List.inj_on_of_nodup_map unique.1.2.1 seen.1 edit.pivot.1 (addr.symm.trans eq))
      obtain ⟨w,mw,id,point,_⟩ := stable _ v m ne
      obtain ⟨leader,tag⟩ := still_top edit seen.1 seen.2
      refine ⟨u q,fun _ _ => rfl,fun _ => ?_⟩
      rw [leader]
      exact ⟨w,mw,by rw [point,pt];simp only [real,tag],id.trans addr⟩
    by_cases show_ : q ∈ J.visible
    · obtain ⟨w,m,pt⟩ := on_lane sources show_
      exact ⟨w.addr,fun m n => (seen ⟨m,n⟩).elim,fun _ => ⟨w,m,pt,rfl⟩⟩
    exact ⟨u q,fun _ _ => rfl,fun m => (show_ m).elim⟩
  choose u' spec using each
  exact ⟨u',fun q => (spec q).2,fun q => (spec q).1⟩

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
