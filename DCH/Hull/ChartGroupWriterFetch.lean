module

public import DCH.Hull.ChartGroupWriterCard
import Mathlib.Tactic

/-! Follow the shell, base, and ticket links to the stable line handle used by the resident index. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program Text Packed)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Buckets.Packet (LineStack)

theorem stack_more (stk : LineStack c m w ids) (ext : Preserves m k) : LineStack c k w ids := by
  induction ids generalizing w with
  | nil => exact stk
  | cons x xs ih =>
    obtain ⟨i,row,rfl,rd,active,ptr,tail⟩ := stk
    exact ⟨_,_,rfl,ext _ _ rd,active,ptr,ih tail⟩

def test : Comparison 16 := .equal 6 11
def mark : Slot.Primary.Text :=
  .seq (assign (.clear 11)) (.branch (.equal 5 11) (assign (.constant 1 6)) (assign (.clear 6)))

def marked (s : Work) := (s.put 11 .nil).put 6 (Slot.Batch.bit (s.reg 5) .nil)
theorem mark_exec (s : Work) : mark.exec s=some (marked s) := by
  by_cases eq : s.reg 5=.nil <;>
    simp [mark,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,
      Slot.Batch.bit,marked,eq]

def Guard (s : Work) := test.target s=some (decide (s.reg 5≠.nil))

theorem marked_guard (s : Work) : Guard (marked s) := by
  by_cases eq : s.reg 5=.nil <;>
    simp [Guard,test,Comparison.target,Store.put,Slot.Batch.bit,marked,eq]

def fetch : Slot.Primary.Text := ops [.read 5 0 1,.read 1 5 1,.read 1 3 1,.read 5 1 5]
def stack : Slot.Primary.Text := .seq (assign (.copy 7 0)) mark
def line : Slot.Primary.Program := .seq 0 (fetch.code 0) (.seq 0 push (stack.code 0))
def lines : Slot.Primary.Program := .repeatWhile test 0 line

def Held (s t : Work) := ∀i : Reg,8 ≤ i.val → i.val < 15 → i ≠ 11 → t.reg i=s.reg i

theorem Held.trans (a : Held s t) (b : Held t u) : Held s u :=
  fun i lo hi ne => (b i lo hi ne).trans (a i lo hi ne)

theorem fetch_runs (s : Work) (space : Buffer A s m frame)
    (input : PointsOn A c m (s.reg 5) (p::ps)) :
    ∃u,(fetch.code 0).Runs s u 8 s.size ∧ Buffer A u m frame ∧ u.reg 0=s.reg 0 ∧
      u.reg 1=.ptr (c.registry.nodes.address (.line (c.tag p))) ∧ c.line (c.tag p) ∧
      PointsOn A c m (u.reg 5) ps ∧ Held s u := by
  obtain ⟨i,v,b,w,a,ptr,hit,base,rd,addr,card,rest⟩ := input
  obtain ⟨data,h,_,_,_,target⟩ := card.data
  let u := (((s.put 1 (v 0)).put 1 (w 5)).put 1 (data 3)).put 5 (v 1)
  have ev : fetch.exec s=some u := by
    simp [fetch,ops,Script.exec,Atom.exec,Store.put,u,ptr,space.read hit,base,space.read rd,
      addr,space.fixed h]
  refine ⟨u,(fetch.sound 0 ev).1,⟨space.heap,space.apart,space.release,space.live⟩,rfl,target,card.active,rest,?_⟩
  intro j lo _ _
  have diff (r : Reg) (h : r.val < 8) : j≠r := fun eq => Nat.not_lt_of_ge lo (eq.symm ▸ h)
  simp [u,Store.put,Function.update_of_ne (diff 1 (by decide)),Function.update_of_ne (diff 5 (by decide))]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
