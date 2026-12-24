module

public import DCH.JoinDelete.ExtractorPaired
public import DCH.Merger.Machine.ScanPivotNativeFork
import Mathlib.Tactic

/-! A common budget for the public relation and the native implementation.
The native Create clock includes publication and packet conversion. The
edit clock includes reporting and the physical search for the tangent. -/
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

def creationFee (n m : ℕ) := 112*n+43*m+141
def editFee (n m : ℕ) := 437+337*n+377*m

def published (n : ℕ) (a : CallResult σ) : CallResult σ :=
  {a with time:=max a.time (creationFee n a.output.length),peak:=max a.peak (4*n+3)}

def charged (L : List Point) (a : CallResult σ) : CallResult σ :=
  {a with time:=a.time+editFee L.length a.output.length}

def priced (op : Operations σ) : Operations σ where
  create A B ans := ∃a,op.create A B a ∧ ans=published (A.length+B.length) a
  replace s d i L ans := ∃a,op.replace s d i L a ∧ ans=charged L a
  read := op.read
  space := op.space

theorem priced_spec (ok : Spec op rep φ C) : Spec (priced op) rep φ (C+437) where
  locators := ok.locators
  live s I loc ready := (ok.live _ _ _ ready).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  create_total I legal := by
    obtain ⟨a,h⟩ := ok.create_total I legal
    exact ⟨_,a,h,rfl⟩
  create_correct I legal ans run := by
    obtain ⟨a,h,rfl⟩ := run
    obtain ⟨loc,ready,out,time,peak⟩ := ok.create_correct _ legal a h
    have len : a.output.length≤I.left.length+I.right.length := by
      rw [out,List.length_map]
      exact SharedHandle.Creation.visible_length _
    refine ⟨loc,ready,out,?_,?_⟩ <;>
      simp only [published,creationFee,Nat.add_mul] <;> omega
  replace_total s I loc ready d p L legal := by
    obtain ⟨a,h⟩ := ok.replace_total _ _ _ ready d p L legal
    exact ⟨_,a,h,rfl⟩
  replace_correct s I loc ready d p L legal ans run := by
    obtain ⟨a,h,rfl⟩ := run
    obtain ⟨next,ok',out,same,time,peak⟩ := ok.replace_correct _ _ _ ready d p L legal a h
    refine ⟨next,ok',out,same,?_,?_⟩ <;>
      simp only [charged,editFee,Nat.add_mul] <;> omega

abbrev publicOps := priced impl

theorem public_spec : Spec publicOps layout credit_ billed_ := priced_spec verified

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
