module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordMark
import Mathlib.Tactic

/-! A new shortcut owns copies of its two defining points. The live
caches, needed by future walks, are pinned in the last two fields of
the cut header at the instant of creation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}


def pin (c : Cut) (l r : Loc) (top : Option ℕ) : Row :=
  Function.update (Function.update (cutRow c .nil (optPtr top)) 8 (.ptr l.cache)) 9 (.ptr r.cache)

structure Block (g : Heap) (c : Cut) (l r : Loc) (top : Option ℕ) : Prop where
  inv : Inventory g c.ids
  defnL : g.lookup c.left.cache = some (cutPointRow l.point)
  defnR : g.lookup c.right.cache = some (cutPointRow r.point)
  header : g.lookup c.addr = some (pin c l r top)
  left : c.left = {l with cache := c.left.cache}
  right : c.right = {r with cache := c.right.cache}
  hits : c.hitSites = noHits

theorem Block.size (a : Block g c l r top) : g.keys.card = 3 := by
  rw [a.inv.count]
  rfl

def issue : Micro :=
  .seqList [.alloc 9,.write 9 0 13,.write 9 1 14,.write 9 2 4,.write 9 8 3,.write 9 9 7]

def create : Code :=
  .seq 8 ((Cuts.savePoint 7 14).toRoutine 8)
    (.seq 8 ((Cuts.savePoint 3 13).toRoutine 8) (issue.toRoutine 8))

theorem create_runs (left : s.reg 3 = .ptr l.cache) (right : s.reg 7 = .ptr r.cache)
    (lp : TaggedPointRow s.heap l.cache l.point) (rp : TaggedPointRow s.heap r.cache r.point)
    (head : s.reg 4 = optPtr top) :
    ∃ t h c, create.Runs s t 40 (s.size+3) ∧ Split t.heap h s.heap ∧
      Block h c l r top ∧ t.reg 9 = .ptr c.addr ∧
      ∀ k : Fin 16, k.val < 9 → t.reg k = s.reg k := by
  have sp : Split s.heap ∅ s.heap := ⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩
  let v := s.heap.keys.sup Nat.succ
  let y := Cuts.saved s 14 v r.point
  have one := Cuts.savePoint_runs right rp (dst:=14) (.inr rfl) (by decide)
  have fr : v ∉ s.heap := FingerTree24Mut.fresh_notMem_heap _
  have xy : Split y.heap _ s.heap := sp.insert fr (cutPointRow r.point)
  have lp' : TaggedPointRow y.heap l.cache l.point := by
    obtain ⟨_,lk,rest⟩ := lp
    exact ⟨_,xy.eq ▸ TieBookWrapper.rightRead xy.sep lk,rest⟩
  let u := y.heap.keys.sup Nat.succ
  let z := Cuts.saved y 13 u l.point
  have two := Cuts.savePoint_runs (s:=y) (src:=3) left lp' (dst:=13) (.inl rfl) (by decide)
  obtain ⟨fl,n⟩ := xy.fresh (i:=u) (FingerTree24Mut.fresh_notMem_heap _)
  have xz : Split z.heap _ s.heap := xy.insert n (cutPointRow l.point)
  let j := z.heap.keys.sup Nat.succ
  let c : Cut := ⟨j,{l with cache := u},{r with cache := v},noHits⟩
  let t : Mem := ⟨(z.put 9 (.ptr j)).reg,z.heap.insert j (pin c l r top)⟩
  have ev : issue.exec z = some t := by
    have eq : z.reg 4 = optPtr top := head
    have le : z.reg 3 = .ptr l.cache := left
    have ri : z.reg 7 = .ptr r.cache := right
    have lc : z.reg 13 = .ptr u := rfl
    have rc : z.reg 14 = .ptr v := rfl
    simp +decide [issue,Step.seqList,Step.exec,t,j,Store.put,eq,le,ri,lc,rc]
    congr 1
    funext k
    fin_cases k <;> rfl
  obtain ⟨fc,fresh⟩ := xz.fresh (i:=j) (FingerTree24Mut.fresh_notMem_heap _)
  have uv : u ≠ v := fun e => fl (by simp [e])
  have ju : j ≠ u := fun e => fc (by simp [e])
  have jv : j ≠ v := fun e => fc (by simp [e])
  have run := Routine.seq_runs 8 one (Routine.seq_runs 8 two (Step.sound _ 8 ev).1)
  have sy : y.size ≤ s.size+1 := one.output_size
  have sz : z.size ≤ y.size+1 := two.output_size
  refine ⟨t,_,c,run.mono (by decide) ?_,xz.insert fresh _,⟨?_,?_,?_,Finmap.lookup_insert _,
    rfl,rfl,rfl⟩,rfl,?_⟩
  · change max (s.size+1) (max (y.size+1) (z.size+1)) ≤ _
    omega
  · apply Inventory.from_keys
    · simp [keys_insert_eq,Cut.ids,c]
    simp [Cut.ids,c,ju,jv,uv]
  · exact (Finmap.lookup_insert_of_ne _ ju.symm).trans (Finmap.lookup_insert _)
  · exact (Finmap.lookup_insert_of_ne _ jv.symm).trans
      ((Finmap.lookup_insert_of_ne _ uv.symm).trans (Finmap.lookup_insert _))
  intro k hk
  have ne (i : Fin 16) (hi : 9 ≤ i.val) : k ≠ i := by intro e;subst k;omega
  simp only [t,z,y,Cuts.saved,Store.put,Function.update_of_ne (ne 9 (by decide)),
    Function.update_of_ne (ne 10 (by decide)),Function.update_of_ne (ne 11 (by decide)),
    Function.update_of_ne (ne 12 (by decide)),Function.update_of_ne (ne 13 (by decide)),
    Function.update_of_ne (ne 14 (by decide))]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
