module
public import DCH.Unified.Merger.DisjointCoreCreate.FindOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge Back
namespace Find

def Terminal (xs : List Loc) (u : Loc) := ∃ ys, xs = ys++[u]

inductive Advance (xs : List Loc) (q : Loc) : Loc → Loc → ℕ → Prop
  | stop {u} (end_ : cmp q.point u.point ≠ .gt ∨ Terminal xs u) : Advance xs q u u 0
  | move {u w y n} (next_ : Consecutive xs u w) (lt : cmp q.point u.point = .gt)
      (rest : Advance xs q w y n) : Advance xs q u y (n+1)

variable {I J : Inputs} {x : Data} {t : Params} {p q a u v b : Loc}

theorem test (pr : Projection x I J t) (a : p ∈ x.all) (b : q ∈ x.all) :
    cmp p.point q.point = .gt ↔ X t q < X t p := by
  have h := pr.le a b
  simp only [CertRefine.PerturbBridge.before,bne_iff_ne] at h
  exact not_iff_not.mp (h.trans not_lt.symm)

theorem advance {a u : Loc} (pr : Projection x I J t) (m : q ∈ x.all)
    (e : Consecutive (x.lane p.side) a u) (lo : X t a < X t q) :
    ∃ i y n, Advance (x.lane p.side) q u y n ∧ Consecutive (x.lane p.side) i y ∧
      X t i < X t q ∧ (X t q ≤ X t y ∨ ∀ z ∈ x.lane p.side, X t z ≤ X t y) ∧
      n + rank J t a ≤ rank J t q := by
  have bound := mono J lo.le
  by_cases go : X t u < X t q
  · have n := (test pr m (inAll e.mem.2)).mpr go
    by_cases more : ∃ w, Consecutive (x.lane p.side) u w
    · obtain ⟨w,link⟩ := more
      have less := strict pr (inAll e.mem.2) (lt pr e)
      have lim := mono J go.le
      obtain ⟨i,y,k,walk,adj,h,z,sz⟩ := advance pr m link go
      exact ⟨i,y,_,.move link n walk,adj,h,z,by omega⟩
    have last : Terminal (x.lane p.side) u := by
      obtain ⟨ys,zs,eq⟩ := List.append_of_mem e.mem.2
      cases zs with
      | nil => exact ⟨ys,eq⟩
      | cons w ws => exact (more ⟨w,ys,ws,eq⟩).elim
    exact ⟨a,u,0,.stop (.inr last),e,lo,.inr (fun z k => le_of_not_gt fun h =>
      more (forward (sorted pr _) e.mem.2 k h)),by omega⟩
  exact ⟨a,u,0,.stop (.inl (mt (test pr m (inAll e.mem.2)).mp go)),e,lo,
    .inl (le_of_not_gt go),by omega⟩
termination_by rank J t q - rank J t a
decreasing_by omega

end Find
end DCH.Unified.Merger.DisjointCoreCreate
