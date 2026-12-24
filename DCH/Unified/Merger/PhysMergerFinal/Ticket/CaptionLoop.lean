module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.CaptionRead
import Mathlib.Tactic

/-! Scan the six slots independently and leave all address registers intact. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

open SpineFront SpineCore ArchivePath Extract
open Cost (Recorded Words Encodes)
variable {j : Fin 6} {args : Fin 64 → Word} {tab : IncidentTable}

theorem Caption.transfer (c : Caption w args j o) {other : Fin 64 → Word}
    (same : ∀ i, other (caption j i) = args (caption j i)) : Caption w other j o := by
  obtain ⟨a,b,row,rd,m,n⟩ := c
  exact ⟨(same _).trans a,(same _).trans b,_,rd,(same _).trans m,(same _).trans n⟩

theorem prefix_off (i : Fin 32) (j : Fin 6) (k : Fin 4) : Fin.castAdd 32 i ≠ caption j k := by
  intro eq
  have e := congrArg Fin.val eq
  change i.val = 32+(Cost.slot j k).val at e
  omega

def readExtras : List (Fin 6) → Step 64 10
  | [] => .skip
  | j::js => .seq (readExtra j) (readExtras js)

variable {js : List (Fin 6)}

theorem readExtras_exec {s : Store 64 10} (live : ViewGraph w.x root base g tab) (ov : SpineOverlay w.x g h)
    (sp : Split s.heap h f) (zero : s.reg 4 = .nil)
    (nd : js.Nodup)
    (args : ∀ j ∈ js, s.reg (ptrSlot j) = .nil ∨ ∃ o ∈ damageOwners w.x w.lo w.a.pivot w.hi,
      s.reg (ptrSlot j) = .ptr o.addr) :
    ∃ t, (readExtras js).exec s = some t ∧ t.heap = s.heap ∧
      (∀ i, (∀ j ∈ js, ∀ k, i ≠ caption j k) → t.reg i = s.reg i) ∧
      ∀ j ∈ js, (s.reg (ptrSlot j) = .nil) ∨
        ∃ o ∈ damageOwners w.x w.lo w.a.pivot w.hi, s.reg (ptrSlot j) = .ptr o.addr ∧ Caption w t.reg j o := by
  induction js generalizing s with
  | nil => exact ⟨s,rfl,rfl,fun _ _ => rfl,by simp⟩
  | cons j js ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u,ev,hp,keep,word⟩ : ∃ u, (readExtra j).exec s = some u ∧ u.heap = s.heap ∧
        (∀ i, (∀ k, i ≠ caption j k) → u.reg i = s.reg i) ∧
        ((s.reg (ptrSlot j) = .nil) ∨
        ∃ o ∈ damageOwners w.x w.lo w.a.pivot w.hi, s.reg (ptrSlot j) = .ptr o.addr ∧ Caption w u.reg j o) := by
      rcases args j List.mem_cons_self with nil|⟨o,m,ptr⟩
      · exact ⟨s,Step.exec_ifEq_true (nil.trans zero.symm) (Step.exec_skip _),rfl,fun _ _ => rfl,.inl nil⟩
      obtain ⟨u,ev,hp,key,keep⟩ := readExtra_exec (w:=w) live ov sp zero (owners_mem m) ptr
      exact ⟨u,ev,hp,keep,.inr ⟨o,m,ptr,key⟩⟩
    have ne (i) (m : i ∈ js) (k l) : caption i k ≠ caption j l := by
      have : i ≠ j := fun e => no (e ▸ m)
      intro eq
      have e := congrArg Fin.val eq
      change 32 + (8+4*i.val+k.val) = 32+(8+4*j.val+l.val) at e
      omega
    have blocked (i j k) : ptrSlot i ≠ caption j k := prefix_off (Cost.slot i 3) j k
    have rest (i) (m : i ∈ js) : u.reg (ptrSlot i) = s.reg (ptrSlot i) := keep _ (fun k => blocked i j k)
    obtain ⟨t,go,e,stable,ws⟩ := ih (s:=u) (hp.symm ▸ sp)
      ((keep _ (fun k => prefix_off 4 j k)).trans zero) nd
      (fun i m => by rw [rest i m];exact args i (.tail _ m))
    refine ⟨t,Step.exec_seq ev go,e.trans hp,fun i off => (stable i (fun j m => off j (.tail _ m))).trans
      (keep _ (off j List.mem_cons_self)),?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|n
    · have here (k) := stable (caption i k) (fun j m l => (ne j m l k).symm)
      rcases word with nil|⟨o,m,key,cap⟩
      · exact .inl nil
      exact .inr ⟨o,m,key,cap.transfer here⟩
    rw [←rest _ n];exact ws _ n


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
