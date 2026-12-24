module

public import DCH.Hull.ChartGroupNativeValue
import Mathlib.Tactic

/-! The next join is written at a distinct queue cell. All pending
pairs and the roots of all unconsumed operands survive that write. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

def Tape (H : Rows 9) (b : ℕ) : List Cell → Prop
  | [] => True
  | z::zs => (∃v,H.lookup z.addr=some v ∧ v 0=atHead zs b ∧
      v 1=z.value.write b 1 ∧ v 2=z.value.write b 2) ∧ Tape H b zs

theorem Tape.advance (q : Tape H b zs) (more : Extends H J)
    (hit : J.lookup i=some v) : Tape (patch J i v w) b zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨u,rd,head,left,right⟩,rest⟩ := q
    have now := more _ _ rd
    refine ⟨?_,ih rest⟩
    by_cases eq : z.addr=i
    · rw [eq,hit] at now
      cases Option.some.inj now
      rw [eq]
      exact ⟨_,Finmap.lookup_insert _,head,left,right⟩
    · exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans now,head,left,right⟩

structure Ready (d : JoinDelete.Physical.Directory) (H : Rows 9)
    (xs : List Cell) (bs : List (Block rep)) (zs : List Cell) (b : ℕ) : Prop where
  stock : Stock d H xs bs
  pending : Tape H b zs
  unique : ((xs++zs).map Cell.addr++[b]).Nodup
  hole : FingerTree.Code.read H b 0=some .nil

variable {u : Cell}

theorem Ready.unused (q : Ready d H xs bs (u::zs) b) :
    u.addr≠b ∧ u.addr∉xs.map Cell.addr := by
  have nd := q.unique
  rw [List.map_append,List.map_cons,List.append_assoc,List.cons_append] at nd
  obtain ⟨_,un,dis⟩ := List.nodup_append.mp nd
  exact ⟨fun eq => (List.nodup_cons.mp un).1
    (List.mem_append_right _ (List.mem_singleton.mpr eq)),fun mem => dis _ mem _ (.head _) rfl⟩

theorem Ready.writable (q : Ready d H xs bs (u::zs) b) (more : Extends H J) :
    ScratchWrite J u.addr := by
  obtain ⟨row,rd,ptr,_,kind⟩ := q.pending.1
  have now := more _ _ rd
  constructor
  · intro pt node slot
    obtain ⟨num,at_⟩ := slot.baseRow
    have val : row 0=.ptr pt := by simpa [FingerTree.Code.read,now] using slot.payload
    have equal := ptr.symm.trans val
    have tail := q.pending.2
    cases zs with
    | nil =>
      have eq : b=pt := Word.ptr.inj equal
      rw [←eq,Merger.Physical.SourceSplice.Extends.read more q.hole] at at_
      cases at_
    | cons hd rest =>
      have eq : hd.addr=pt := Word.ptr.inj equal
      obtain ⟨r,hit,next_,_⟩ := tail.1
      rw [←eq] at at_
      have bad : r 0=.scalar num := by simpa [FingerTree.Code.read,more _ _ hit] using at_
      rw [next_] at bad;cases rest <;> cases bad
  · intro top
    obtain ⟨n,count⟩ := top.count
    have bad : row 2=.scalar n := by simpa [FingerTree.Code.read,now] using count
    rw [kind] at bad;cases eq : u.value <;> simp [eq,Item.write] at bad

theorem Ready.advance (q : Ready d H (x::y::xs) (l::r::bs) (u::zs) b)
    (more : Extends H J) (hit : J.lookup u.addr=some v)
    (present : Present out) (result : Root d J out.lines w) :
    Ready d (patch J u.addr v w) (xs++[u]) (bs++[out]) zs b := by
  have nd := q.unique
  simp only [List.cons_append,List.map_cons,List.nodup_cons] at nd
  have safe := q.writable more
  refine ⟨?_,q.pending.2.advance more hit,?_,(patch_read hit _ _ (by decide)).trans
    (Merger.Physical.SourceSplice.Extends.read more q.hole)⟩
  · have old : Stock d H xs bs := by
      have stock := q.stock
      cases stock with
      | cons _ tail => cases tail with | cons _ rest => exact rest
    have miss := q.unused.2
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    have new_ : Value d (patch J u.addr v w) u out :=
      ⟨present,_,Finmap.lookup_insert _,⟨updateRoot result hit w safe⟩⟩
    exact List.rel_append (old.advance more hit miss.2.2 safe) (.cons new_ .nil)
  · rw [List.append_assoc,List.singleton_append];exact nd.2.2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
