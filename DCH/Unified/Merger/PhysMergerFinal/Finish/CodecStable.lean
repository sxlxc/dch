module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecMask
import Mathlib.Tactic

/-! The compression predicate does not depend on which logical witness of
the same heap the edit obtains. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

variable {y : Data}

def label (v : Loc) := (v.addr,v.shortcut)

theorem Rows.labels (a : Rows x root h) (b : Rows y root h) (d : Bool) :
    (x.lane d).map label = (y.lane d).map label := by
  have eq : front ((x.lane d).map Loc.addr) = front ((y.lane d).map Loc.addr) := by
    have e := Option.some.inj (a.header.symm.trans b.header)
    cases d
    · exact congrFun e 0
    exact congrFun e 1
  suffices go : ∀ pre tail xs ys, x.lane d = pre ++ tail → y.lane d = xs ++ ys →
      front (tail.map Loc.addr) = front (ys.map Loc.addr) → tail.map label = ys.map label from
    go [] _ [] _ (by simp) (by simp) eq
  intro pre tail
  induction tail generalizing pre with
  | nil =>
    intro xs ys _ _ hdr
    cases ys <;> first | rfl | contradiction
  | cons v tail ih =>
    intro xs ys left right hdr
    cases ys with
    | nil => contradiction
    | cons w ys =>
      have addr : v.addr = w.addr := Word.ptr.inj hdr
      obtain ⟨_,lk,n,p⟩ := a.cell d pre v tail left
      obtain ⟨_,rd,m,q⟩ := b.cell d xs w ys right
      rw [addr] at lk
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      have equal : v.shortcut = w.shortcut := by
        have key := p.symm.trans q
        cases e : v.shortcut <;> cases f : w.shortcut <;> simp [e,f,optPtr] at key ⊢;exact key
      rw [List.map_cons,List.map_cons,ih (pre++[v]) (xs++[w]) ys (by simp [left]) (by simp [right])
        (n.symm.trans m)]
      simp [label,addr,equal]

theorem Rows.transport (a : Rows x root h) (b : Rows y root h) (m : Deep x i) : Deep y i := by
  obtain ⟨d,pre,l,v,r,tail,lane,rfl,left,center,right,lm,rm⟩ := m
  have eq := b.labels a d
  rw [lane,List.map_append,List.map_cons,List.map_cons,List.map_cons] at eq
  obtain ⟨ps,ys,cut,_,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨p,ys₁,rfl,pair,rest₁⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨q,ys₂,rfl,mid,rest₂⟩ := List.map_eq_cons_iff.mp rest₁
  obtain ⟨z,ys₃,rfl,last,_⟩ := List.map_eq_cons_iff.mp rest₂
  refine ⟨d,ps,p,q,z,ys₃,cut,congrArg Prod.fst mid,?_⟩
  rw [show p.shortcut = l.shortcut from congrArg Prod.snd pair,
      show q.shortcut = v.shortcut from congrArg Prod.snd mid,
      show z.shortcut = r.shortcut from congrArg Prod.snd last]
  exact ⟨left,center,right,lm,rm⟩

theorem Rows.reinterpret (a : Rows x root h) (b : Rows y root h)
    (packed : Compressed x h g) : Compressed y h g :=
  packed.change (fun _ _ => ⟨a.transport b,b.transport a⟩)

structure Buried (l v r : Loc) : Prop where
  left : l.shortcut = v.shortcut
  right : r.shortcut = v.shortcut
  marked : v.shortcut ≠ none

theorem Rows.buried (a : Rows x root h) (lane : x.lane d = pre ++ l::v::r::tail)
    (m : Deep x v.addr) : Buried l v r := by
  have pos : x.lane d = (pre++[l]) ++ v::r::tail := by simp [lane]
  have triple := (a.deep_iff pos).mp m
  simp [before,after,opt_eq] at triple
  exact ⟨triple.2.1,triple.2.2,triple.1⟩

theorem Rows.neighbor (a : Rows x root h) (lane : x.lane d = pre ++ l::r::tail)
    (m : Deep x l.addr ∨ Deep x r.addr) : l.shortcut = r.shortcut := by
  rcases m with m|m
  · exact (opt_eq.mp ((a.deep_iff lane).mp m).2.2).symm
  have pos : x.lane d = (pre++[l]) ++ r::tail := by simp [lane]
  simpa [before,opt_eq] using ((a.deep_iff pos).mp m).2.1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
