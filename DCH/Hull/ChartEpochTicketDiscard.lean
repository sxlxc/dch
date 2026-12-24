module

public import DCH.Hull.ChartEpochTicketTerminal
public import DCH.Hull.ChartBucketDiscard
import Mathlib.Tactic

/-! An external ticket retirement uses the same dispatcher and potential as publication. The line may have a physical resident even though the canonical owner is gone. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {A : ArchiveRows}
variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

theorem operand_fixed {i r} (stay : temp.Fixed (machine.loaded s i r) t) (j : Fin 7) :
    t.extra (operand 105 j)=s.extra (operand 105 j) := by
  have off (x : Fin 39) : temp.work x≠operand 105 j :=
    (JournalAdapter.separated j (Fin.castAdd 66 x)).symm
  rw [stay _ off,(machine.loaded_ports s i r).2.1]
  exact Function.update_of_ne (JournalAdapter.separated j cursor) ..

set_option maxRecDepth 4096 in
theorem Prepared.discard {keep : BlockImage j → Prop} (old : Prepared a idx (.erase l::cs) s h c f A keep)
    (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) (guard : machine.Guard s)
    (reason : idx.db.links.canonical.owner l=none ∨
      ∀u,¬(one a idx (.erase l)).ret.data.db.links.dirty u) :
    let dest := idx.db.links.actual.owner l
    let next := (one a idx (.erase l)).ret.data
    ∃i r t k g n,s.extra machine.cursor=.ptr i ∧ h.lookup i=some r ∧
      decide (r 1=.nil)=Driver.kind (.erase l) ∧
      (machine.callee (.erase l)).Runs (machine.loaded s i r) t n (s.size+roomPeak f c.page dest) ∧
      (Routine.seq (port 0) (machine.fetch.code (port 0)) machine.dispatch).Runs
        s t (n+14) (s.size+roomPeak f c.page dest) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ t.extra machine.cursor=r 0 ∧
      Prepared a next cs t k c g A keep ∧ c.step h k f g next.db ∧
      t.extra (operand 105 2)=s.extra (operand 105 2) ∧ c.space k g≤c.space h f ∧
      n+c.potential g next≤c.potential f idx+roomCost f c.page true dest+198 := by
  obtain ⟨i,r,q,fb,ptr,rd,cut,archive,ready,args,tail,start⟩ := old.start
  obtain ⟨heap,regs,_,_,_,arg,_⟩ := machine.loaded_ports s i r
  obtain ⟨t,k,g,n,go,post,dis,fixed,remaining,edit,space,paid⟩ :=
    start.remove temp (heap.trans eq) apart args.2.2.2 (arg.trans args.2.1)
  have selected : (machine.callee (.erase l)).Runs (machine.loaded s i r) t n
      (s.size+roomPeak f c.page (idx.db.links.actual.owner l)) := go
  have kind : decide (r 1=.nil)=Driver.kind (.erase l) := by simp [args.1,Driver.kind]
  have get := machine.fetch_runs s ptr (by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd])
  have result := Routine.seq_runs (port 0) get (machine.dispatch_runs guard kind selected)
  have outside (x) : temp.work x≠machine.cursor := by rw [pointer];exact temp.ranks _ _
  have cursor_ : t.extra machine.cursor=r 0 := by
    rw [fixed machine.cursor outside,regs,Function.update_self]
  have project : (one a idx (.erase l)).ret.data=Buckets.discard c idx l := by
    rw [Buckets.discard,old.registry.naming.2.1];rfl
  rw [project] at edit reason
  obtain ⟨updated,_,less⟩ := archive.discard reason edit
  have nav := Buckets.Split.stable (out:=Buckets.discard c idx l) ready edit rfl
  refine ⟨i,r,t,k,g,n,ptr,rd,kind,selected,result.mono (by omega) (by omega),post,dis,
    cursor_,⟨remaining,(operand_fixed fixed 1).trans old.root,?_⟩,?_,operand_fixed fixed 2,space,?_⟩
  · rw [project,operand_fixed fixed 2,cursor_]
    exact ⟨q,fb,cut,updated,nav,tail⟩
  · rw [project];exact edit
  · have bound := Nat.mul_le_mul_left c.price less
    dsimp only [Config.potential]
    rw [project]
    omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
