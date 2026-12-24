module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Indexed
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Split
import Mathlib.Tactic

/-! Isolate one worklist element and restore its old successor after
the indexed loop and the deallocation of its temporary tree. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Contact.Bank} {site : SiteData} {p q l r : Word}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}


variable {r₀ : Scratch} {input : Triple} {events : List Event} {W : EdgeWindows S (discretize T H)}
  {B : ℕ} {pre : List Loc}

open Decode (Op Forest Inventory link)


def load (s : State) (a b : Contact.Bank) (z : Aux) (r : Scratch) := state (packScan s a b) z r

def pin (i : Fin R_tp) := reg (main (primary i))
def detach : Step Device 10 := .seq (.read (pin (port 0)) 9 (reg (aux 0)))
  (.write (pin (port 0)) 9 (pin (slot (arg 9))))
def restore : Step Device 10 := .copy (reg (aux 0)) (pin (port 0))
def cell : Hardware := .seq guard (detach.toRoutine guard) (.seq guard indexed (restore.toRoutine guard))

theorem get (s : State) (a b : Contact.Bank) (z : Aux) (r : Scratch) (i) :
    (load s a b z r).reg (pin i) = s.reg i := (state_main ..).trans (packScan.get ..)

theorem unpack (u : Triple) : ∃ s a b, u = packScan s a b := by
  let v := u.base (R:=R_tp+R_tp) (K:=R_tp)
  let s := v.base (R:=R_tp) (K:=R_tp)
  have one : s.extend (v.extra (R:=R_tp) (K:=R_tp)) = v := Store.extend_base _
  have two : v.extend (u.extra (R:=R_tp+R_tp) (K:=R_tp)) = u := Store.extend_base _
  refine ⟨s,v.extra (R:=R_tp) (K:=R_tp),u.extra (R:=R_tp+R_tp) (K:=R_tp),?_⟩
  rw [packScan,one,two]

theorem detach_runs (head : s.reg (port 0) = .ptr site.addr) (nil : saved s (arg 9) = .nil)
    (rd : s.heap.lookup site.addr = some (siteRow site p q l r w)) :
    (detach.toRoutine guard).Runs (load s a b z r₀)
      (load (alone s site p q l r) a b (Function.update z 0 w) r₀) 3 s.size := by
  have row : Function.update (siteRow site p q l r w) 9 .nil = siteRow site p q l r := by
    funext i;fin_cases i <;> rfl
  have cur : (siteRow site p q l r w) 9 = w := rfl
  change s.reg (slot (arg 9)) = .nil at nil
  have mem : (packScan s a b).heap = s.heap := rfl
  refine (Step.sound _ _ ?_).1
  simp [detach,Step.exec,load,pin,state_main,packScan.get,head,state_heap,mem,rd,
    cur,aux_put,nil,row]
  rfl

theorem restore_runs {w' : Word} (w : z 0 = w') :
    (restore.toRoutine guard).Runs (load s a b z r₀) (load (s.put (port 0) w') a b z r₀) 1 s.size := by
  refine (Step.sound _ _ ?_).1
  simp only [restore,Step.exec,load,state_aux,w]
  simp only [state,pin,reg,main,primary,packScan,put_left]

theorem Available.alone (ok : Available x sd h τ s.heap j B)
    (rd : s.heap.lookup j.z.addr = some (siteRow j.z p q l r w)) :
    Available x sd h τ (Refine.alone s j.z p q l r).heap j B := by
  apply ok.move
  · have row (w : Word) : siteRow j.z p q l r w 7 = l := rfl
    simp [field,Refine.alone,rd,row]
  have row (w : Word) : siteRow j.z p q l r w 8 = r := rfl
  simp [field,Refine.alone,rd,row]

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
