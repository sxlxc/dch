module

public import DCH.Hull.ChartSlotPeelAnswerDark
public import DCH.JoinDelete.ExtractorRouteBeacon
import Mathlib.Tactic

/-! Advertise the exact visible chain and return both residual trees, ownership, locator stacks and live flags. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open JoinDelete.Physical.ExtractorGate.Routed
variable {area : Rows 6} {last : ℕ → ℕ} {new_ : ExtractorMove.Mem}

namespace Answer
open Upward (reports)
open JoinDelete.ReplyPath (remaining)
variable {ps : List Point}
def lightBudget (X : List Cell) (bs : List Bill) (lower third : ℕ) :=
  413*X.length+989+(bs.map Bill.credit).sum+
    (Site.birthRate Books.rate+106)*(1+(X.length+lower)+third)

def LitPair (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node i owner : ℕ) (l r : Block rep)
    (X Y B : List Cell) (s u : Machine) (K : Rows 9) (bs : List Bill)
    (ps : List Point) (w : Word) :=
  leafPoints Y=vertexFinset l.lines ∧ Y.map Cell.point=UpperChain l.lines ∧
    ∃Z,∃hidden : Block rep,
      hidden.lines=left l.lines ∧ hidden.weight=l.weight ∧
      Family hs ranks ∅ d K hidden node Z ∧ Family hs ranks ∅ d K r i B ∧
      ∃n n' k x y ans out,
        Site.Wired d (Bind.window u K) owner node i (leafPoints Y) (left l.lines) r.lines
          (Y.length+Z.length) B.length (fun _ => []) n n' k x y ans out ∧

        ∃l' r' P Q,∃dst : ExtractorMove.Mem,
          Site.Attached d K (x.movedTo n'.heap) y n' l' r' l.lines r.lines P Q (fun _ => []) k ∧

          (Site.advertise.bank 4).Runs k dst (5*Q.length+9) k.size ∧
          Site.Lit k.heap dst.heap Q ∧ dst.size=k.size ∧
          dst.reg 0=head Q ∧ dst.reg 13=.ptr r' ∧ Merger.Physical.Chain dst.heap 1 Q ∧
          Q.map Cell.point=UpperChain (l.lines∪r.lines) ∧
          (∀y∈Q,y.base=d.base y.point) ∧
          Site.Signalled d K (x.movedTo dst.heap) (y.movedTo dst.heap) (l.lines∪r.lines)
            (slotsOf P Q) l' r' owner Y (left l.lines) r.lines false false (fun _ => true) ∧
          Family hs ranks ∅ d dst.heap hidden node Z ∧ Family hs ranks ∅ d dst.heap r i B ∧
          Held d dst.heap ps w ∧

          time X bs+Site.setupTime ans out P Q+1+(5*Q.length+9)+(bs.map Bill.reserve).sum+
            Site.equity (x.movedTo dst.heap) (y.movedTo dst.heap)≤lightBudget X bs Z.length B.length ∧
          max (s.size+peak X bs) (Site.footprint (Bind.window u K) n k x y ans out)≤
            capacity s X bs Z.length B.length

theorem light (h : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs)
    (tree : Mint.Tree hs ranks d H l node X) (third : Mint.Tree hs ranks d H r i B)
    (ready : Route hs ranks d owner node i l r Y B (Bind.window u K) (fun _ => []))
    (kept : Held d K ps w) :
    LitPair hs ranks d node i owner l r X Y B s u K bs ps w := by
  obtain ⟨other,Z,hidden,rest,lines,mass,n,n',k,x,y,ans,out,joined,_⟩ := ready
  obtain ⟨_,_,_,_,_,_,placed,_,stage,_⟩ := h.phases
  have fee := h.invoice
  obtain ⟨xs,_,_,len⟩ := h.orders
  obtain ⟨points,_,eq⟩ := placed.sets
  obtain ⟨base,flags⟩ := before_attach h tree third
  obtain ⟨l',r',P,Q,dst,attach,run,change,hd,root,chain,same,signs,bound⟩ :=
    joined.light stage.placed stage.owns (by rw [eq];exact base)
      (by intro q hq i hi;cases hi) (live:=fun _ => true) (by rw [eq];exact flags)
  rw [eq] at attach signs

  have meta_ := after_publish attach
  have final_ := lit change (attach.flags base _ flags).2.2
  refine ⟨points,xs,Z,hidden,lines,mass,rest,other,
    n,n',k,x,y,ans,out,joined,l',r',P,Q,dst,attach,run,change,same,hd,root,chain,
    attach.setup.right.points,attach.setup.right.handles,signs,
    final_.tree (meta_.tree rest),final_.tree (meta_.tree other),
    (kept.changed meta_).changed final_,?_,?_⟩
  · rw [len] at bound
    unfold lightBudget
    omega
  have size := joined.peak
  rw [len] at size
  have maxSize : (Bind.window u K).size≤u.size := by
    change K.keys.card≤(small u).heap.keys.card
    apply Finset.card_le_card
    intro z hz
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hz
    obtain ⟨r,lk,_⟩ := (h.start.data.heap.at_ _ _ rd).low
    have mem : z∈area.keys := Finmap.mem_of_lookup_eq_some lk
    rw [h.start.data.union,Finmap.keys_union]
    exact Finset.mem_union_left _ mem
  have high := h.run.output_size
  unfold capacity
  omega


end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
