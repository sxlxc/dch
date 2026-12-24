module

public import DCH.Hull.ChartSlotPeelAnchorAwaken
import Mathlib.Tactic

/-! A first visit pays for the cold ascent and initiates the next manager. Warm visits reuse that exact manager. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
open Charged (Ledger JoinCall)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
variable {e e' : Ledger} {ticks high : ℕ}
local notation "input_" => (packet v.chosen.lines p)
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)

open JoinDelete.Physical.ReplyCopy (Passed)
open JoinDelete.Physical.ForkPath (Packet)
variable {first : Word}

open Compact.Zig.Port.Anchor (startCost startPeak open_stored Opened)
open Compact.Zig.RimDelete (count count_delta visible_count)
open Merger.Physical.PaperReplace.Direct
open Merger.Physical.PaperReplace.Direct.Junction.Gaps.Books (ResidentState)
open JoinDelete.Physical.ExtractorMove (Local)

local notation "size_" => Compact.Zig.RimDelete.count
theorem warmup_volume (run : Went v w s c skipped) :
    charge v skipped ≤
      2665+392*size_ v.before+376*(input_).length+1183*(report_).length := by
  have vis := visible_count v.before
  rw [show v.before.visible=UpperChain v.lines from JoinDelete.inputsAt_visible ..] at vis
  have lim := run.receipt.limit
  have bound : (v.before.side (!v.side)).length≤size_ v.before := by
    cases v.side <;> simp [Merger.Inputs.side,Compact.Zig.RimDelete.count]
  rw [charge,stepCost_exact]
  omega

private theorem sum_price {a b c n m r t k : ℕ}
    (cl : a≤2665+392*n+376*b+1183*c)
    (pay : t+k≤4+r*(1+m))
    (equal : m+1=n+b) :
    a+t+k≤(r+3000)*(1+n)+(r+3000)*(1+b+c) := by
  have delta := Nat.mul_le_mul_left r (show 1+m≤1+n+(1+b+c) by omega)
  rw [Nat.mul_add r (1+n)] at delta
  rw [Nat.add_mul,Nat.add_mul r]
  omega

def First (v : Layer hs ranks d p H) (s : Store 16 9) (e : Ledger)
    (c : Store 16 9) (ticks high : ℕ) :=
  ∃skipped time_,climb.Runs s c (charge v skipped) c.size ∧
    Awaken c v.after e time_ high ∧ ticks=charge v skipped+time_

theorem warmup_cost (ret : Went v w s c skipped)
    (cost : ticks+e.phi≤4+lowerRate*(1+size_ v.after))
    (delta : size_ v.after+1=size_ v.before+(input_).length) :
    charge v skipped+ticks+e.phi≤(lowerRate+3000)*(1+size_ v.before)+(lowerRate+3000)*(1+(input_).length+(report_).length) := by
  exact sum_price (warmup_volume ret) cost delta

theorem ascend_first (pending : Dormant v s.heap w)
    (curr : s.reg 8=.ptr v.y.addr) (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p) :
    ∃e skip c ticks high,First v s e c ticks high ∧
      ticks+e.phi≤(lowerRate+3000)*(1+size_ v.before)+(lowerRate+3000)*(1+(input_).length+(report_).length) ∧
      high≤c.size+lowerSpace*(1+size_ v.before+(input_).length) ∧
      Went v w s c skip ∧ Scratch v c.heap ∧ Renewed v e c.heap := by
  obtain ⟨bad,c,run,ret⟩ := climb_runs pending curr win
    (active _ v.selected_tree.current.thread) v.index.current
  have scratch := first_scratch pending curr win active v.index.current run
  obtain ⟨e,ticks,cap,ok,warm,cost,room⟩ := awaken ret scratch
  have delta := count_delta (I:=v.before) pending.lower_ready.legal v.lower.1
  rw [v.lower.2.1] at delta
  refine ⟨e,bad,c,_,_,⟨bad,ticks,run,ok,rfl⟩,warmup_cost (e:=e) ret cost delta,
    room.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _),ret,scratch,warm⟩
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
