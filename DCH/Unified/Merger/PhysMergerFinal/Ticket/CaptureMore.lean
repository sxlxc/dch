module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.CaptionLoop
import Mathlib.Tactic

/-! Duplicate the damage journal with an attached record of old site links and locator addresses. -/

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


def captureMore : Routine 64 10 := .seq 4 ((Cost.prep.toRoutine 4).bank 32)
  (.seq 4 ((readExtras (List.finRange 6)).toRoutine 4)
    (((Cost.readAll (List.finRange 6)).toRoutine 4).bank 32))

theorem captureMore_runs {m : Store 64 10}
    (sp : Split m.heap h f) (ptr : m.reg 0 = .ptr w.a.pivot.addr) :
    ∃ t, captureMore.Runs m t 500 m.size ∧ t.heap = m.heap ∧ Captured w t.reg := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,_,_,live,ov⟩ := post.input
  let s := m.base (R:=32) (K:=32)
  let extra := m.extra (R:=32) (K:=32)
  obtain ⟨u,ev,hp,nodes,valid,all⟩ := Cost.prep_exec (s:=s) live ov post.near sp ptr
  obtain ⟨t,run,eq,_,each⟩ := Cost.readAll_exec (s:=u) (a:=w.a) (lo:=w.lo) (hi:=w.hi)
    live ov (hp.symm ▸ sp) nodes.zero (List.nodup_finRange 6) (fun j _ => valid j)
  obtain ⟨t',full,_,log⟩ := Cost.capture_exec (s:=s) live ov post.logical post.near sp ptr
  cases Option.some.inj (full.symm.trans (Step.exec_seq ev run))
  let b₀ := u.extend extra
  have base : b₀.base (R:=32) (K:=32) = u := Store.base_extend _ _
  have val (j) : b₀.reg (ptrSlot j) = u.reg (Cost.slot j 3) := by simp [b₀,ptrSlot,Store.extend]
  obtain ⟨v,more,same,keep,cap⟩ := readExtras_exec (s:=b₀) (w:=w) live ov
    (show Split u.heap h f from hp.symm ▸ sp)
    (by change (b₀.base (R:=32) (K:=32)).reg 4 = _;rw [base,nodes.zero])
    (List.nodup_finRange 6) (fun j _ => by rw [val];exact valid j)
  have pre : v.base (R:=32) (K:=32) = u := by
    rw [←base]
    refine (Store.mk.injEq ..).mpr ⟨?_,same⟩
    funext i;exact keep _ (fun j _ k => prefix_off i j k)
  let dst := t.extend (v.extra (R:=32) (K:=32))
  have first := Routine.bank_runs _ extra (Step.sound _ 4 ev).1
  change Routine.Runs _ ((m.base (R:=32) (K:=32)).extend m.extra) b₀ _ _ at first
  rw [Store.extend_base] at first
  have last := Routine.bank_runs _ (v.extra (R:=32) (K:=32)) (Step.sound _ 4 run).1
  have ix : u.extend (v.extra (R:=32) (K:=32)) = v := by rw [←pre,Store.extend_base]
  rw [ix] at last
  have call := Routine.seq_runs 4 first (Routine.seq_runs 4 (Step.sound _ 4 more).1 last)
  have small : u.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  refine ⟨dst,call.mono (by decide) ?_,eq.trans hp,?_⟩
  · change max s.size (max (u.size+0) u.size) ≤ s.size;omega
  have keys : dst.reg ∘ Fin.castAdd 32 = t.reg := by funext i;simp [dst,Store.extend]
  refine ⟨by rw [keys];exact log,?_⟩
  intro j
  rcases each j (by simp) with nil|⟨o,m,pt,word⟩
  · left
    exact (congrFun keys _).trans nil.2
  right
  rw [keys]
  refine ⟨o,owners_mem m,word,?_⟩
  rcases cap j (by simp) with zero|⟨q,mq,ck,res⟩
  · rw [val,pt] at zero;contradiction
  obtain rfl := owner_injective live.graph post.logical (owners_mem m) (owners_mem mq)
    (Word.ptr.inj (pt.symm.trans ((val _).symm.trans ck)))
  apply res.transfer
  intro i
  exact Banks.right_reg t.reg (v.extra (R:=32) (K:=32)) t.heap (Cost.slot j i)

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
