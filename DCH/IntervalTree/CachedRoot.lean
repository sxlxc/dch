module

public import DCH.IntervalTree.CachedCost
import Mathlib.Tactic

/-! The public insertion-only endpoint tree starts empty and handles root
growth. Costs sum over the actual sequence of searches and repairs. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Cached
open Cslib.Algorithms.Lean
open scoped Classical

inductive Root
  | empty
  | live (h : ℕ) (t : Tree h)

namespace Root
def keys : Root → List ℝ | .empty => [] | .live h t => Cached.keys h t
def nodes : Root → ℕ | .empty => 0 | .live h t => Cached.nodes h t
def height : Root → ℕ | .empty => 0 | .live h _ => h
def Valid (g : ℕ) : Root → Prop | .empty => True | .live h t => Cached.Valid g 2 h t

def pair {h : ℕ} (a b : Tree h) : Tree (h+1) :=
  ⟨2,Directory.link (.tip (entry h a)) (.tip (entry h b))⟩

theorem pair_keys {h : ℕ} (a b : Tree h) : Cached.keys (h+1) (pair a b) = Cached.keys h a ++ Cached.keys h b := by
  simp [pair,Cached.keys,Store.entries,Directory.link,Directory.page,Page.entries]

theorem pair_nodes {h : ℕ} (a b : Tree h) : Cached.nodes (h+1) (pair a b) = 1+Cached.nodes h a+Cached.nodes h b := by
  simp [pair,Cached.nodes,Store.entries,Directory.link,Directory.page,Page.entries,Nat.add_assoc]

theorem pair_valid {g h : ℕ} (hg : 2 ≤ g) (a b : Tree h) (va : Cached.Valid g g h a) (vb : Cached.Valid g g h b)
    (gap : (entry h a).hi < (entry h b).lo) : Cached.Valid g 2 (h+1) (pair a b) := by
  have ord : [entry h a,entry h b].Pairwise (fun l r => l.hi < r.lo) := by simpa using gap
  have wa := ((extrema va).bound _ (extrema va).first).2
  have wb := ((extrema vb).bound _ (extrema vb).first).2
  have widths : ∀ c ∈ [entry h a,entry h b], c.lo ≤ c.hi := by
    intro c hc; rcases List.mem_cons.mp hc with rfl|tail
    · exact wa
    · simpa [List.mem_singleton.mp tail] using wb
  have wf := Directory.wf_link (l := .tip (entry h a)) (r := .tip (entry h b))
    ⟨trivial,rfl,rfl⟩ ⟨trivial,rfl,rfl⟩ ord widths
  refine ⟨⟨rfl,le_rfl,by change 2 ≤ 2*g; omega,?_,ord,widths,wf⟩,?_⟩
  · change 1 ≤ Nat.clog 2 (2*g)
    exact (show 1 = Nat.clog 2 2 by decide) ▸ Nat.clog_mono_right _ (by omega : 2 ≤ 2*g)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|tail
    · simpa using And.intro (rfl : entry h a = entry h a) va
    · obtain rfl := List.mem_singleton.mp tail
      simpa using And.intro (rfl : entry h b = entry h b) vb

def finish (h : ℕ) : Growth (Tree h) → Root | .one a => .live h a | .two a b => .live (h+1) (pair a b)

def add (g : ℕ) (x : ℝ) : Root → TimeM ℕ Root
  | .empty => ⟨.live 0 x,2⟩
  | .live h t =>
    let c := grow g x h t
    ⟨finish h c.ret,c.time+8⟩

theorem step {g} (hg : 2 ≤ g) (x : ℝ) (t : Root) (vt : t.Valid g) :
    let s := add g x t
    s.ret.Valid g ∧ (∀ y, y ∈ s.ret.keys ↔ y = x ∨ y ∈ t.keys) ∧
      s.time+scanPrice g*t.nodes ≤ scanPrice g*s.ret.nodes+(t.height+1)*levelPrice g+8 := by
  cases t with
  | empty =>
    exact ⟨trivial,by intro y; change y ∈ [x] ↔ y = x ∨ y ∈ []; simp,by change 2+_*0 ≤ _; omega⟩
  | live h t =>
    let c := grow g x h t
    have ok := grow_correct _ hg x h 2 t vt
    have bound := grow_cost hg x h t vt
    change c.time + scanPrice g*(Cached.nodes h t+c.ret.extra) ≤
      scanPrice g*totalNodes h c.ret + (h+1)*levelPrice g at bound
    change Correct g 2 h x t c.ret at ok
    change (finish h c.ret).Valid g ∧ (∀ y, y ∈ (finish h c.ret).keys ↔ _) ∧
      c.time+8+scanPrice g*Cached.nodes h t ≤ scanPrice g*(finish h c.ret).nodes+(h+1)*levelPrice g+8
    generalize eq : c.ret = v at ok bound ⊢
    cases v with
    | one a =>
      have valid := ok.valid a (by simp [Growth.elems])
      have lhs (y : ℝ) := ok.membership y
      refine ⟨valid,fun y => by simpa [finish,keys,Growth.elems] using lhs y,?_⟩
      simp only [Growth.extra,Nat.add_zero,totalNodes,Growth.elems,List.map_singleton,List.sum_singleton] at bound
      change c.time+8+_ ≤ scanPrice g*Cached.nodes h a+_+8; omega
    | two a b =>
      have va := ok.valid a (by simp [Growth.elems])
      have vb := ok.valid b (by simp [Growth.elems])
      have sep : (entry h a).hi < (entry h b).lo := by simpa [Growth.elems,Growth.map] using ok.spans
      refine ⟨pair_valid hg _ _ va vb sep,?_,?_⟩
      · intro y; change y ∈ Cached.keys (h+1) (pair a b) ↔ _
        rw [pair_keys]; simpa [Growth.elems,keys] using ok.membership y
      · change c.time+8+_ ≤ scanPrice g*Cached.nodes (h+1) (pair a b)+_+8
        rw [pair_nodes]
        simp [totalNodes,Growth.elems,Growth.extra,Nat.mul_add] at bound ⊢
        omega

theorem bounds {g} (hg : 2 ≤ g) (t : Root) (valid : t.Valid g) :
    t.height ≤ Nat.log g t.keys.length+1 ∧ t.nodes ≤ 2*t.keys.length ∧ t.keys.Nodup := by
  cases t with
  | empty => simp [height,keys,nodes]
  | live h t =>
    have nd := (key_order valid).nodup
    refine ⟨?_,?_,nd⟩
    · cases h with
      | zero => exact Nat.zero_le _
      | succ h =>
        obtain ⟨p,children⟩ := valid
        have ne := t.dir.page.entries_nonempty
        let a := t.entries.head ne
        have ha : a ∈ t.entries := List.head_mem ne
        have small := (node_bounds hg a.data (children _ ha).2).1
        have sub := (List.singleton_sublist.mpr ha).flatMap (fun c => Cached.keys h c.data)
        have w : g^h ≤ (Cached.keys (h+1) t).length := small.trans (by simpa [Cached.keys] using sub.length_le)
        have pos := (pow_pos (by omega : 0 < g) h).trans_le w
        exact Nat.add_le_add_right ((Nat.le_log_iff_pow_le (by omega) pos.ne').mpr w) 1
    · cases h with
      | zero => exact (by decide : 1 ≤ 2)
      | succ h =>
        obtain ⟨p,children⟩ := valid
        have agg (cs : List (Child (Tree h))) (all : ∀ c ∈ cs, Cached.Valid g g h c.data) :
            (cs.map (fun c => Cached.nodes h c.data)).sum + cs.length ≤ 2*(cs.flatMap (fun c => Cached.keys h c.data)).length := by
          induction cs with
          | nil => simp
          | cons a xs ih =>
            have ha := (node_bounds hg a.data (all _ (by simp))).2
            have hs := ih (fun c hc => all _ (by simp [hc]))
            simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,Nat.mul_add]; omega
        have total := agg t.entries (fun c hc => (children _ hc).2)
        have two : 2 ≤ t.entries.length := p.count ▸ p.lower
        change 1+_ ≤ 2*(t.entries.flatMap _).length; omega

def run (g : ℕ) : List ℝ → TimeM ℕ Root
  | [] => ⟨.empty,0⟩
  | x::xs =>
    let pre := run g xs
    let post := add g x pre.ret
    ⟨post.ret,pre.time+post.time⟩

theorem run_correct {g} (hg : 2 ≤ g) (xs : List ℝ) :
    let t := (run g xs).ret
    t.Valid g ∧ t.keys.toFinset = xs.toFinset := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons x xs ih =>
    have ⟨wf,mem,_⟩ := step hg x _ ih.1
    refine ⟨wf,?_⟩
    ext y
    simp only [List.toFinset_cons,Finset.mem_insert,List.mem_toFinset]
    change y ∈ (add g x (run g xs).ret).ret.keys ↔ _
    rw [mem]
    have eq := Finset.ext_iff.mp ih.2 y
    simpa using or_congr Iff.rfl eq

theorem run_size {g} (hg : 2 ≤ g) (xs : List ℝ) :
    (run g xs).ret.keys.length ≤ xs.length := by
  have ⟨wf,eq⟩ := run_correct hg xs
  have nd := (bounds hg _ wf).2.2
  rw [←List.toFinset_card_of_nodup nd,eq]
  exact List.toFinset_card_le _

theorem run_cost {g} (hg : 2 ≤ g) (xs : List ℝ) :
    (run g xs).time ≤ xs.length*((Nat.log g xs.length+2)*levelPrice g + 2*scanPrice g + 8) := by
  have sum (xs : List ℝ) : (run g xs).time ≤ scanPrice g*(run g xs).ret.nodes +
      xs.length*((Nat.log g xs.length+2)*levelPrice g+8) := by
    induction xs with
    | nil => simp [run,nodes]
    | cons x xs ih =>
      have wf := (run_correct hg xs).1
      have s := (step hg x _ wf).2.2
      have height := (bounds hg _ wf).1.trans (Nat.add_le_add_right (Nat.log_mono_right (run_size hg xs)) 1)
      have h := Nat.mul_le_mul_right (levelPrice g) (show (run g xs).ret.height+1 ≤ Nat.log g xs.length+2 by omega)
      have lim := Nat.mul_le_mul_right (levelPrice g)
        (Nat.add_le_add_right (Nat.log_mono_right (b := g) (Nat.le_succ xs.length)) 2)
      have total := Nat.mul_le_mul_left (xs.length+1) (Nat.add_le_add_right lim 8)
      change (run g xs).time+(add g x (run g xs).ret).time ≤
        scanPrice g*(add g x (run g xs).ret).ret.nodes+(xs.length+1)*_
      change _ ≤ scanPrice g*(add g x (run g xs).ret).ret.nodes+
        (xs.length+1)*((Nat.log g (xs.length+1)+2)*levelPrice g+8)
      apply le_trans _ (Nat.add_le_add_left total _)
      rw [Nat.add_one_mul]
      omega
  have bound := (bounds hg _ (run_correct hg xs).1).2.1.trans (Nat.mul_le_mul_left 2 (run_size hg xs))
  have paid := Nat.mul_le_mul_left (scanPrice g) bound
  calc
    _ ≤ _ := sum xs
    _ ≤ scanPrice g*(2*xs.length)+xs.length*((Nat.log g xs.length+2)*levelPrice g+8) := by omega
    _ = _ := by ring

end Root
end DCH.IntervalTree.BTree.Cached
