module

public import DCH.Hull.ChartSlotOwnerSelect
import Mathlib.Tactic

/-! Allocate a counted empty root on the same packed release spine, preserving all old logical addresses and saved metadata. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)

def beginMint : Note := assign (.copy 25 15)
def stampMint : Note := ops [.assignment (.constant 0 2),.write 7 2 2,.write 7 4 4,
  .assignment (.copy 15 25)]
def mint : Code37 := .seq 0 (beginMint.code 0)
  (.seq 0 ((Primary.one 4).bank 21) (.seq 0 ((Primary.one 7).bank 21) (stampMint.code 0)))
def blankNode : Primary.Record := Function.update (fun _ => .nil) 2 (.scalar 0)
def nodeRow (b : ℕ) (tail : Word) : Slot.Row :=
  Function.update (Function.update (Primary.blank tail) 2 (.scalar 0)) 4 (.ptr b)

structure Minted (s t : Desk) (w k : Rows 6) (a b : ℕ) : Prop where
  keep : Preserves w k
  newLow : a∉w
  newHigh : b∉w
  different : b≠a
  root : Pair k a b blankNode
  addr : t.reg 7=.ptr a
  slot : t.reg 8=s.reg 8
  held : handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25)
  extra : ∀i : Fin 37, 26 ≤ i.val → t.reg i=s.reg i

variable {t : Desk} {i b : ℕ} {k : Rows 6}

theorem Minted.keepPacked (ok : Minted s t w k a b) (data_ : Packed H w mate) :
    Packed (H.insert a blankNode) k (Function.update mate a b) := by
  apply Packed.insert _ (data_.outside ok.newLow) (data_.outside ok.newHigh) ok.different ok.root
  apply data_.move
  intro j mem
  obtain ⟨v,h⟩ := Finmap.mem_iff.mp mem
  exact (ok.keep _ _ h).trans h.symm

theorem Minted.kept (ok : Minted s t w k a b) (H : Rows 9) (mate : ℕ→ℕ) :
    Kept H w mate (H.insert a blankNode) k (Function.update mate a b) := by
  refine ⟨fun _ v rd => ⟨v,ok.keep _ _ rd,rfl⟩,?_⟩
  intro i mem off
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp mem
  exact ⟨(ok.keep _ _ rd).trans rd.symm,off.add (a:=a) (b:=b) (fun eq => ok.newLow (eq ▸ mem))
    (fun eq => ok.newHigh (eq.symm ▸ mem)) _⟩

set_option maxRecDepth 4096 in
theorem mint_runs (s : Desk) (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (rel : Release w (s.reg 25)) :
    ∃t k a b,mint.Runs s t 25 (s.size+2) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Release k (t.reg 25) ∧ Minted s t w k a b := by
  let u := s.put 15 (s.reg 25)
  have ev : beginMint.exec s=some u := rfl
  obtain ⟨hi,y,b,high,yh,yd,yr,hnew,ydef,hptr,hkeep⟩ :=
    Primary.one_runs (u.base (R:=16) (K:=21)) 4 (by decide) eq dis rel
  let x := hi.extend (u.extra (R:=16) (K:=21))
  obtain ⟨lo,z,a,low,zh,zd,zr,lnew,zdef,lptr,lkeep⟩ :=
    Primary.one_runs (x.base (R:=16) (K:=21)) 7 (by decide) yh yd yr
  let v := lo.extend (x.extra (R:=16) (K:=21))
  let k := z.insert a (nodeRow b (x.reg 15))
  let t : Desk := ⟨((v.put 2 (.scalar 0)).put 25 (v.reg 15)).reg,k ∪ frame⟩
  have diff : b≠a := fun id => lnew (id ▸ (show b∈y by rw [ydef];simp))
  have off : a∉w := fun m => lnew (by rw [ydef];exact Finmap.mem_insert.mpr (.inr m))
  have hi_ : v.reg 4=.ptr b := (lkeep 4 (by decide) (by decide)).trans hptr
  have lo_ : v.reg 7=.ptr a := lptr
  have read_ : z.lookup a=some (Primary.blank (x.reg 15)) := by rw [zdef];exact Finmap.lookup_insert _
  have edit : Blocks.Rewrite z k [a] := Blocks.Rewrite.patch read_ rfl
  have put : stampMint.exec v=some t := by
    have heap : v.heap=z ∪ frame := zh
    have hit : v.heap.lookup a=some (Primary.blank (x.reg 15)) := by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read_),read_]
    simp [stampMint,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,lo_,hit,hi_,
      t,k,nodeRow,←Finmap.insert_union,←heap]
  have bank₁ := (Primary.one 4).bank_runs (u.extra (R:=16) (K:=21)) high
  have bank₂ := (Primary.one 7).bank_runs (x.extra (R:=16) (K:=21)) low
  rw [Store.extend_base] at bank₁ bank₂
  have full := Routine.seq_runs 0 (beginMint.sound 0 ev).1
    (Routine.seq_runs 0 bank₁ (Routine.seq_runs 0 bank₂ (stampMint.sound 0 put).1))
  have upper_ : k.lookup b=some (Primary.blank (s.reg 25)) := by
    rw [edit.outside _ (by simp [diff]),zdef,Finmap.lookup_insert_of_ne _ diff,ydef]
    exact Finmap.lookup_insert _
  have kept (j : Reg) (nh : j≠4) (nl : j≠7) (nr : j≠15) :
      lo.reg j=(u.base (R:=16) (K:=21)).reg j :=
    by have same := lkeep j nl nr;unfold x at same;rw [Store.base_extend] at same;exact same.trans (hkeep j nh nr)
  refine ⟨t,k,a,b,full.mono (by decide) ?_,rfl,edit.away zd,edit.keep zr,?_,off,hnew,diff,
    ⟨⟨_,Finmap.lookup_insert _,?_⟩,⟨_,upper_,?_⟩⟩,lptr,kept 8 (by decide) (by decide) (by decide),?_,?_⟩
  · have sx : x.size≤s.size+1 := high.output_size
    have sv : v.size≤x.size+1 := low.output_size
    change max s.size (max (s.size+1) (max (x.size+1) v.size))≤_
    omega
  · intro i row rd
    have mem := Finmap.mem_of_lookup_eq_some rd
    have na : i≠a := fun eq => off (eq ▸ mem)
    have nb : i≠b := fun eq => hnew (eq ▸ mem)
    rw [edit.outside _ (by simp [na]),zdef,ydef,Finmap.lookup_insert_of_ne _ na,
      Finmap.lookup_insert_of_ne _ nb,rd]
  · intro f;fin_cases f <;> rfl
  · intro f;fin_cases f <;> rfl
  · funext i;fin_cases i
    · exact kept 5 (by decide) (by decide) (by decide)
    · exact kept 10 (by decide) (by decide) (by decide)
    · exact kept 12 (by decide) (by decide) (by decide)
    · exact kept 13 (by decide) (by decide) (by decide)
    · exact kept 14 (by decide) (by decide) (by decide)
    · rfl
  · intro i h;fin_cases i <;> first | rfl | contradiction

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
