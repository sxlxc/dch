module

public import DCH.JoinDelete.ExtractorNative
public import DCH.Merger.Machine.ScanPivotNativeZigCall
import Mathlib.Tactic

/-! The first edit after every creation permits any alternation of the
two disjoint source chains. The reserve is consumed by this call. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

theorem funded {a : CallResult Cache} (call : publicOps.create I.left I.right a) :
    Handle.firstPass I≤a.state.reserve := by
  obtain ⟨b,run,rfl⟩ := call
  obtain ⟨r,π,g,time,peak,_,_,_,rfl⟩ := run
  exact Nat.le_add_left ..

theorem spent {alg next a}
    (done_ : Response alg D dir u t s I loc d p L a next) : a.state.reserve=0 := by
  obtain ⟨raw,run,rfl⟩ := done_.run
  obtain ⟨x,r,π,_,_,_,rfl⟩ := run
  rfl

theorem mixed (ok : layout s I loc) (before : Stored D dir l r A B I loc.locate u.heap)
    (arg : u.reg 0=.ptr (loc.locate p)) (root : u.reg 9=.ptr dir)
    (packet : Packet D u.heap L (u.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive after_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (first : Handle.firstPass I≤s.reserve) :
    ∃t ans next,Response Zig.algorithm D dir u t s I loc d p L ans next := by
  obtain ⟨skipped,t,es,g,path,run,_,out⟩ := Zig.runs before arg root packet legal away dis private_
  have limit := path.limit
  have splice := count_splice p L (I.side d)
  refine ⟨t,response (alg:=Zig.algorithm) ok legal run out ?_⟩
  unfold Handle.firstPass at first
  unfold editFee
  cases d <;> simp only [Inputs.replace,Inputs.write,Inputs.side,Bool.false_eq_true,↓reduceIte] at limit splice ⊢ <;> omega

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
