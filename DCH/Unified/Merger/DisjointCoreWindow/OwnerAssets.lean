module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open TaggedLane SymbolicApply

variable {h g : Heap} {vs : List Loc} {x : Data} {lo p hi : Loc} {owner : TaggedPoint → Word}
  {e : Option Endpoints} {s t : Store R_win 10} {ls ns : List ℕ}

theorem assigned_word (x : Data) (lo p hi v : Loc) :
    optPtr (assigned x lo p hi v).shortcut = winnerWord x lo p hi v.point := by
  unfold assigned winnerWord ownerWord expectedOwnerWord
  cases List.find? _ _ <;> rfl

theorem Committed.assets (res : Committed h g (winnerWord x lo p hi) vs) (prior : Assets h vs) :
    Assets g (vs.map (assigned x lo p hi)) := by
  intro z mz
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
  obtain ⟨⟨c,cache,ptr⟩,u,⟨⟨r,rd,inc,_⟩,rec_⟩,off⟩ := prior v mv
  have record : u.addr ∉ vs.map Loc.addr := by
    intro m
    obtain ⟨w,mw,e⟩ := List.mem_map.mp m
    exact (off _ mw).1 e.symm
  have atLoc (i) {row : Row} (lk : h.lookup i = some row) :
      ∃ q, g.lookup i = some q ∧ q 6 = row 6 := by
    by_cases m : i ∈ vs.map Loc.addr
    · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
      obtain ⟨old,eq,after_⟩ := res.locs _ mw
      cases Option.some.inj (lk.symm.trans eq)
      exact ⟨_,after_,rfl⟩
    exact ⟨_,(res.away _ m).trans lk,rfl⟩
  obtain ⟨_,new_,same⟩ := atLoc _ cache
  obtain ⟨old,eq,lk⟩ := res.locs _ mv
  cases Option.some.inj (rd.symm.trans eq)
  refine ⟨⟨_,new_,same.trans ptr⟩,u,⟨⟨_,lk,inc,?_⟩,(res.away _ record).trans rec_⟩,?_⟩
  · rw [Function.update_self,assigned_word]
  intro w mw
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mw
  exact off q mq

theorem Committed.fields (res : Committed h g owner vs)
    {i : ℕ} {row : Row} (lk : h.lookup i = some row) :
    ∃ q, g.lookup i = some q ∧ q 5 = row 5 := by
  by_cases m : i ∈ vs.map Loc.addr
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    obtain ⟨old,eq,after_⟩ := res.locs _ mw
    cases Option.some.inj (lk.symm.trans eq)
    exact ⟨_,after_,rfl⟩
  exact ⟨_,(res.away _ m).trans lk,rfl⟩

theorem Committed.ends {k w : Heap} (res : Committed s.heap t.heap owner vs)
    (orig : Ends (mainBank s) k ls (vs.map Loc.node) e) (keys : w.keys = k.keys)
    (keep : ∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg (win i) = s.reg (win i)) :
    Ends (mainBank t) w ls (vs.map Loc.node) e := by
  generalize he : vs.map Loc.node = ns at orig ⊢
  cases orig with
  | empty top => exact .empty ((keep 34 (by decide)).trans top)
  | @segment ls ads e ready inside a b c d =>
    obtain ⟨hd,tl,⟨_,lk,ptr⟩,_,rd,last⟩ := ready
    obtain ⟨_,after_,same⟩ := res.fields rd
    rw [← he] at c
    have node : e.firstNode ∈ vs.map Loc.node := by
      cases vs with
      | nil => contradiction
      | cons v vs =>
        have eq : v.node = e.firstNode := Word.ptr.inj c
        rw [← eq];exact List.mem_cons_self
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp node
    have pub := res.nodes _ mv
    rw [eq] at pub
    exact .segment ⟨(keep 34 (by decide)).trans hd,(keep 4 (by decide)).trans tl,
      ⟨_,pub.trans lk,ptr⟩,_,after_,same.trans last⟩ (by
        simp only [Endpoints.inside,← Finmap.mem_keys,keys] at inside ⊢;exact inside) a b (by rw [← he];exact c) d

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
