module

public import DCH.Parametric.TicketTreeFlagsState
import Mathlib.Tactic

/-! The old and new ticket counts distinguish a new ticket, whose owner
is still uninitialized, from a hit on a previously recorded coordinate. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree.Flags
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical

variable {h frame k : ArenaRows} {s t : Wide} {b : TicketBook} {d e : Directory} {p q : Point}
  {n i j : ℕ} {f : Point → Status} {r : Record}

theorem count_test {u v : Full} {x y : ℕ} (a : Numbers u x) (b : Numbers v y) (pos : 0<y) :
    v.reg 16=u.reg 16 ↔ y=x := by
  rcases b with ⟨rfl,_⟩|⟨v₀,_⟩
  · omega
  rcases a with ⟨rfl,u₀,_⟩|⟨u₀,_⟩
  · simp [v₀,u₀,pos.ne']
  simp [v₀,u₀]

structure Issued (h : ArenaRows) (s : Wide) (f : Point → Status) (n : ℕ)
    (p : Point) (i : ℕ) (d : Directory) (b : TicketBook) : Prop where
  tree : Local h (core s) d b
  one : Unique d b
  tickets : b.next≤n
  space : h.keys.card≤2*n
  known : ∀q,f q ≠ .absent → ∃i∈d.ids,d.coord i=q
  words : ∀u∈d.ids,u≠i → d.owner u=encode u (f (d.coord u))
  mem : i∈d.ids
  key : d.coord i=p
  ptr : s.reg 18=.ptr i
  current : (if s.reg 16=s.reg 23 then d.owner i else .nil)=encode i (f p)

theorem Valid.issue (a : Valid h s f n d b)
    (out : Output h frame (core t) d (b.intern p).ret p k e)
    (saved : t.reg 23=s.reg 16) :
    ∃i, Issued k t f (n+1) p i e (b.intern p).ret := by
  obtain ⟨i,mem,ptr,read⟩ := out.located
  have key : e.coord i=p := by simp [Directory.coord,read]
  have span := out.span a.tree a.one mem key
  have one := out.unique a.tree a.one
  have eq : (b.intern p).ret.next=(insert i d.ids).card := by
    rw [←out.local_.model.count,span]
  have positive : 0<(b.intern p).ret.next := by
    rw [←out.local_.model.count];exact Finset.card_pos.mpr ⟨i,mem⟩
  have old : t.reg 16=t.reg 23 ↔ i∈d.ids := by
    rw [saved]
    refine (count_test a.tree.count out.local_.count positive).trans ?_
    rw [eq,←a.tree.model.count]
    by_cases hit : i∈d.ids
    · simp [hit]
    · simp [Finset.card_insert_of_notMem hit,hit]
  refine ⟨i,out.local_,one,?_,?_,?_,?_,mem,key,ptr,?_⟩
  · rw [eq]
    have le := a.tickets
    rw [←a.tree.model.count] at le
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ le)
  · have le := a.space
    have bound := out.bound
    omega
  · intro q active
    obtain ⟨u,m,loc⟩ := a.known q active
    exact ⟨u,(out.survives u m).1,(out.coord m).trans loc⟩
  · intro u hu ne
    rw [span] at hu
    have m := (Finset.mem_insert.mp hu).resolve_left ne
    rw [out.linked u m,a.words u m,out.coord m]
  · split
    · next same =>
        have m := old.mp same
        rw [out.linked i m,a.words _ m,←out.coord m,key]
    · next ne =>
        have empty : f p=.absent := by
          by_contra missing
          obtain ⟨u,m,loc⟩ := a.known p missing
          have same := one.unique i mem u (out.survives u m).1
            (key.trans ((out.coord m).trans loc).symm)
          exact ne (old.mpr (same.symm ▸ m))
        rw [empty];rfl

theorem Issued.commit (a : Issued h s f n p i d b)
    (rd : h.lookup i=some r) (save : Keeps s t) (ptr : t.reg 18=.ptr i) :
    Ready (patch h i r (encode i (f p))) t f n p := by
  let w := encode i (f p)
  have local_ : Local h (core t) d b :=
    a.tree.transfer a.tree.model save.root_ save.count save.exponent
  refine ⟨d.bind i w,b,⟨local_.bound a.mem rd w (core t) rfl,⟨a.one.named,a.one.unique⟩,
    a.tickets,?_,a.known,?_⟩,i,a.mem,a.key,ptr⟩
  · rw [patch_keys rd];exact a.space
  · intro u mu
    change Function.update d.owner i w u=encode u (f (d.coord u))
    by_cases eq : u=i
    · subst u;rw [Function.update_self,a.key]
    rw [Function.update_of_ne eq,a.words _ mu eq]

end DCH.Parametric.Outer.Catalog.TicketTree.Flags
