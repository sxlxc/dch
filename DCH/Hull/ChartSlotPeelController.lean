module

public import DCH.Hull.ChartSlotPeelPublish
import Mathlib.Tactic

/-! One full nonconvex extraction and publication on the routed two-manager controller. -/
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

def slotsOf (A B : List Cell) := added (added (fun _ => []) A) B

def budget (X : List Cell) (bs : List Bill) (lower third : ℕ) :=
  413*X.length+989+(bs.map Bill.credit).sum+
    (Site.birthRate Books.rate+96)*(1+(X.length+lower)+third)

def capacity (s : Machine) (X : List Cell) (bs : List Bill) (lower third : ℕ) :=
  s.size+peak X bs+(Site.startCap Books.rate+4)*(1+(X.length+lower)+third)

def Controller (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node i : ℕ) (frame : Rows 6)
    (l r : Block rep) (X B : List Cell) (s : Machine) (H : Rows 9) (m : Rows 6)
    (mate : ℕ → ℕ) :=
  ∃u K area last Y owner bs,
    Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs ∧
    leafPoints Y=vertexFinset l.lines ∧ Y.map Cell.point=UpperChain l.lines ∧
    ∃Z,∃hidden : Block rep,
      hidden.lines=left l.lines ∧ hidden.weight=l.weight ∧
      Family hs ranks ∅ d K hidden node Z ∧ Family hs ranks ∅ d K r i B ∧
      ∃n n' k x y ans out,
        Site.Wired d (Bind.window u K) owner node i (leafPoints Y) (left l.lines) r.lines
          (Y.length+Z.length) B.length (fun _ => []) n n' k x y ans out ∧

        ∃l' r' P Q,
          Site.Attached d K (x.movedTo n'.heap) y n' l' r' l.lines r.lines P Q (fun _ => []) k ∧
          Site.Active d K (x.movedTo k.heap) (y.movedTo k.heap) (l.lines∪r.lines)
            (slotsOf P Q) l' r' owner Y (left l.lines) r.lines false false ∧
          Family hs ranks ∅ d k.heap hidden node Z ∧ Family hs ranks ∅ d k.heap r i B ∧
          time X bs+Site.setupTime ans out P Q+(bs.map Bill.reserve).sum+
            Site.equity (x.movedTo k.heap) (y.movedTo k.heap)≤budget X bs Z.length B.length ∧
          max (s.size+peak X bs) (Site.footprint (Bind.window u K) n k x y ans out)≤
            capacity s X bs Z.length B.length

theorem Prepared.controller
    (h : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs)
    (tree : Family hs ranks ∅ d H l node X)
    (third : Family hs ranks ∅ d H r i B) (sep : Disjoint r.lines l.lines)
    (earlier : Site.Earlier d H l.lines r.lines (fun _ => [])) :
    Controller hs ranks d node i frame l r X B s H m mate := by
  obtain ⟨other,Z,hidden,rest,lines,mass,n,n',k,x,y,ans,out,joined,l',r',P,Q,
    attach,active,bound⟩ := h.routing tree third sep earlier
  obtain ⟨_,_,_,_,_,_,placed,_⟩ := h.phases
  have fee := h.invoice
  obtain ⟨xs,_,_,len⟩ := h.orders
  obtain ⟨points,_,eq⟩ := placed.sets
  rw [eq] at attach active
  have meta_ := after_publish attach

  refine ⟨u,K,area,last,Y,owner,bs,h,points,xs,Z,hidden,lines,mass,rest,other,
    n,n',k,x,y,ans,out,joined,l',r',P,Q,attach,active,
    meta_.tree rest,meta_.tree other,?_,?_⟩
  · rw [len] at bound
    unfold budget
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

theorem controller_runs (tree : Family hs ranks ∅ d H l node X)
    (joined : 1<l.weight) (ok : Descent.Ready s H mate m frame)
    (closed : Lift.Closed H) (root : s.reg 4=.ptr node)
    (third : Family hs ranks ∅ d H r i B) (sep : Disjoint r.lines l.lines)
    (earlier : Site.Earlier d H l.lines r.lines (fun _ => [])) :
    Controller hs ranks d node i frame l r X B s H m mate := by
  obtain ⟨_,_,_,_,_,_,_,prepared⟩ := launch_runs tree joined ok closed root
  exact prepared.controller tree third sep earlier

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
