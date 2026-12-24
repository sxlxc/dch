module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardWords
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TwoPhaseEngine
namespace Excursion
open Cursor
variable {x y : Data} {d : Bool} {h : Heap} {v w a b : Loc} {c : Cut} {n : ℕ}
  {pre post mid raw : List Loc} {keep : Loc → Bool}

/-- A hop west through an active shortcut skips precisely a contiguous run
of locators marked by that shortcut. -/
theorem skipped (split : x.lane d = pre ++ v :: post)
    (br : DisjointCore.Bracket (x.lane d) c a b) (tag : v.shortcut = some c.addr) :
    ∃ left mid, pre = left ++ a :: mid ∧ ∀ u ∈ mid, u.shortcut = some c.addr := by
  obtain ⟨τ,ord,run⟩ := br.run.exists
  have hit := (run v (by simp [split])).mp tag
  have mem := br.left
  rw [split] at ord mem
  obtain ⟨before,rest,sep⟩ := List.pairwise_append.mp ord
  rcases List.mem_append.mp mem with m|m
  · obtain ⟨left,mid,eq⟩ := List.append_of_mem m
    refine ⟨_,_,eq,?_⟩
    intro u hu
    have mu : u ∈ pre := by simp [eq,hu]
    rw [eq] at before
    exact (run u (by simp [split,mu])).mpr
      ⟨(List.pairwise_cons.mp (List.pairwise_append.mp before).2.1).1 _ hu,
        (sep u mu v List.mem_cons_self).trans hit.2⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact (lt_irrefl _ hit.1).elim
  exact (hit.1.not_ge ((List.pairwise_cons.mp rest).1 _ m).le).elim

def Thin (x : Data) (d : Bool) (keep : Loc → Bool) (limit : ℕ) :=
  ∀ c ∈ x.cuts d, ∀ l s r, x.lane d = l ++ (s ++ r) →
    (∀ v ∈ s, v.shortcut = some c.addr) → (s.filter keep).length ≤ limit

theorem count_le {test : Loc → Bool} (sub : ∀ z, test z = true → keep z = true)
    (s : List Loc) : (s.filter test).length ≤ (s.filter keep).length := by
  induction s with
  | nil => exact le_rfl
  | cons z s ih =>
    by_cases a : test z = true
    · simp [a,sub _ a,ih]
    rw [List.filter_cons_of_neg a,List.filter_cons]
    split
    · rw [List.length_cons];omega
    exact ih

theorem step (p : Physical x h d) (split : x.lane d = pre ++ v :: post)
    (small : Thin x d keep n) (safe : ¬scalarTag h v.addr) :
    ∃ l more q, Hop h false v q ∧ ¬scalarTag h q.addr ∧ x.lane d = l ++ q :: more ∧
      ∀ test : Loc → Bool, (∀ z, test z = true → keep z = true) →
        ((q::more).filter test).length ≤ ((v::post).filter test).length + (n+1) := by
  obtain ⟨row,lk,_,ptr,here⟩ := p.links split
  have here := here.resolve_right (fun m => safe ⟨_,lk,m.1⟩)
  cases pre using List.reverseRecOn with
  | nil =>
    exact ⟨[],_,v,⟨_,lk,.inl ⟨ptr,rfl⟩⟩,safe,split,fun _ _ => Nat.le_add_right ..⟩
  | append_singleton pre q =>
    have prev : row 3 = .ptr q.addr := by
      simpa [DisjointCoreTwoPhase.Direct.last,List.getLast?_append,optPtr] using ptr
    rw [List.append_assoc,List.singleton_append] at split
    have mq : q ∈ x.lane d := by simp [split]
    obtain ⟨r,look,_,_,own⟩ := p.links split
    cases cut : q.shortcut with
    | none =>
      have own := own.clear cut
      rw [cut] at own
      have next := p.readable mq (fun ⟨_,_,_,_,_,_,ne,_⟩ => ne cut)
      refine ⟨_,_,q,⟨_,lk,.inr ⟨_,_,prev,look,.inl ⟨own,rfl⟩⟩⟩,next,split,?_⟩
      intro test _
      rw [List.filter_cons];split <;> simp
    | some i =>
      obtain ⟨c,mc,rfl⟩ := p.owner _ mq i cut
      obtain ⟨_,l,_,br,⟨_,_,la,_,lb,_⟩,_,pin,_,_,west,_⟩ := p.pins _ _ mc
      have own : Cursor.Covered row r c.addr := by
        have tag := own.right (p.rows.unique.of_map) (p:=v) ⟨_,_,split⟩
        rw [cut] at tag
        rcases tag with tag|⟨masked,_,same⟩
        · exact .inl tag
        exact .inr ⟨masked,by rw [here,same];rfl⟩
      obtain ⟨ls,mid,eq,marks⟩ := skipped split br cut
      rw [eq,List.append_assoc,List.cons_append] at split
      refine ⟨_,_,l,⟨_,lk,.inr ⟨_,_,prev,look,.inr ⟨_,_,_,_,own,pin,west,la,lb⟩⟩⟩,
        p.readable br.left (exposed br).1,split,?_⟩
      intro test sub
      have bound := small c mc (ls++[l]) (mid++[q]) (v::post) (by simpa using split)
        (fun u m => by
          rcases List.mem_append.mp m with m|m
          · exact marks u m
          simpa [List.mem_singleton.mp m] using cut)
      have le : ((mid++[q]).filter test).length ≤ n := by
        exact (count_le sub _).trans bound
      rw [show mid ++ q::v::post = (mid++[q]) ++ (v::post) by simp,
        List.filter_cons]
      rw [List.filter_append,List.length_append] at le
      split <;> simp only [List.length_cons,List.filter_append,List.length_append] <;> omega

end Excursion

end DCH.Unified.Merger.PhysMergerFinal.Finish
