module

public import DCH.Hull.ChartSlotPeelShelterLoop
public import DCH.Hull.ChartSlotGroveIndexTracked

public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! Charge the exact adaptive loop, including the old-pair activation reserve and all internal point reports. -/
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

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
open Upward (flag flag_runs live checked guard activation reports)
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bank : ℕ} {src dst : ExtractorMove.Mem} {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

theorem Ascent.path (run : Ascent hs ranks d p H S n T src dst xs work bank) :
    xs.length=n ∧ T⊆S ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆S) := by
  induction run with
  | done => exact ⟨rfl,Finset.Subset.refl _,by simp⟩
  | more v _ _ ih =>
    have sub : v.chosen.lines⊆v.lines := by rw [←v.sides];exact Finset.subset_union_left
    refine ⟨congrArg Nat.succ ih.1,sub.trans ih.2.1,?_⟩
    intro U mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨v.hit,ih.2.1⟩
    exact ih.2.2 U hit

theorem Ascent.space (run : Ascent hs ranks d p H S n T src dst xs work bank) :
    dst.size+3*(packet S p).length=src.size+3*(packet T p).length+7*reports p xs := by
  induction run with
  | done => simp [reports,checked,Store.size,Store.put]
  | @more J n i coins w bad a b c ys v turn _ ih =>
    have eq := turn.size
    change b.size=a.size+_+_ at eq
    change _=a.size+_+7*((packet v.lines p).length+reports p ys)
    omega

theorem Ascent.credits (run : Ascent hs ranks d p H S n T src dst xs work bank) :
    remaining p xs+4*(reports p xs+n)=balance xs := by
  induction run with
  | done => rfl
  | @more J n _ _ _ _ _ _ _ ys v _ _ ih =>
    have paid : credit (v.lines.erase p)+4*((packet v.lines p).length+1)=credit v.lines :=
      JoinDelete.ReplyPath.release v.hit
    change credit (v.lines.erase p)+remaining p ys+
      4*((packet v.lines p).length+reports p ys+(n+1))=credit v.lines+balance ys
    omega

theorem liable_le (v : Layer hs ranks d p H) (bad : List Point) :
    (liable v bad).length≤bad.length := by
  unfold liable
  split <;> simp

theorem Ascent.bill (run : Ascent hs ranks d p H S n T src dst xs work bank) :
    work+2000*(packet S p).length+320*T.card+1100*n ≤
      2000*(packet T p).length+320*S.card+4000*(reports p xs+n)+bank+1 := by
  induction run with
  | done => simp [reports];omega
  | @more J n k coins w bad a b c ys v turn _ ih =>
    have bound := (Layer.skipped turn.receipt).2.2
    have lim := liable_le v bad
    change adaptiveCharge v bad+9+k+_+_+1100*(n+1)≤
      _+_+4000*((packet v.lines p).length+reports p ys+(n+1))+
        (pendingCredit v.pair+coins)+1
    rw [adaptiveCharge,fastCharge]
    omega

theorem Ascent.paid (run : Ascent hs ranks d p H S n T src dst xs work bank) :
    (7+work)+1000*remaining p xs+2000*(packet S p).length+320*T.card+1100*n ≤
      1000*balance xs+2000*(packet T p).length+320*S.card+bank+8 := by
  have cost := run.bill
  have level := run.credits
  omega


variable {rebuilt : Prop} {debt : ℕ}

theorem ascend_runs (ok : Protection hs ranks d p Sound)
    (start : Returning hs ranks d p H node x out n s Sound T bank rebuilt funds debt) :
    ∃t xs work,
      ascend.Runs s t (7+work) t.size ∧
      Ascent hs ranks d p H out.lines n T s t xs work bank ∧
      Landed hs ranks d p out node t (n>0 ∨ rebuilt) funds (debt+28000*(reports p xs+n)+7*bank) ∧
      t.size+3*(packet out.lines p).length=s.size+3*(packet T p).length+7*reports p xs ∧
      (7+work)+1000*remaining p xs+2000*(packet out.lines p).length+320*T.card+1100*n ≤
        1000*balance xs+2000*(packet T p).length+320*out.lines.card+bank+8 := by
  obtain ⟨t,xs,work,loop_,trace,done_⟩ := runLoop ok start
  have room : s.size≤t.size := loop_.input_size
  exact ⟨t,xs,work,(Routine.seq_runs 0 (flag_runs s) loop_).mono le_rfl (max_le room le_rfl),
    trace,done_,trace.space,trace.paid⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
