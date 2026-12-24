module

public import DCH.Hull.ChartSlotGroveQueue
import Mathlib.Tactic

/-! Follow the concrete queue pointers to both registered subtrees, preserving their full representations. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


variable {x y z : Group.Cell} {xs ys zs : List Group.Cell} {a b n : ℕ} {s t : Group.Native.Work}

open Merger.Physical.BridgeCode (Script Atom ops assign)

theorem read_pair (ok : Group.Native.Ready d s.heap (x::y::xs) (l::r::bs) (fork a x y::zs) b)
    (ports : Ports s (fork a x y::zs) b)
    (queue : Queue hs ranks pool d s.heap (x::y::xs) (l::r::bs)) :
    ∃u i j A B,(fetch.code 11).Runs s u 8 s.size ∧ u.heap=s.heap ∧ u.extra=s.extra ∧
      u.reg 12=.ptr i ∧ u.reg 15=.ptr j ∧ Family hs ranks pool d s.heap l i A ∧
      Family hs ranks pool d s.heap r j B ∧ Queue hs ranks pool d s.heap xs bs := by
  obtain ⟨⟨row,rd,_,left,right⟩,_⟩ := ok.pending
  have ptr : s.reg 16=.ptr a := ports.next
  change s.heap.lookup a=some row at rd
  change row 1=.ptr x.addr at left
  change row 2=.ptr y.addr at right
  cases queue with
  | cons lhs tail =>
    cases tail with
    | cons rhs rem =>
      obtain ⟨h,i,A,lh,lp,lo⟩ := lhs
      obtain ⟨k,j,B,rh,rp,hi⟩ := rhs
      let v := pulled s x.addr y.addr (h 3) (k 3)
      have ev : fetch.exec s=some v := by
        simp [fetch,ops,Script.exec,Atom.exec,Store.put,v,pulled,ptr,rd,left,right,lh,rh]
      exact ⟨v,i,j,A,B,(fetch.sound 11 ev).1,rfl,by funext i;fin_cases i <;> rfl,
        lp,rp,lo,hi,rem⟩

theorem present (ok : Group.Native.Ready d s.heap (x::y::xs) (l::r::bs) zs b) :
    Present l ∧ Present r := by
  have stock := ok.stock
  cases stock with
  | cons h tail => cases tail with | cons u _ => exact ⟨h.1,u.1⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
