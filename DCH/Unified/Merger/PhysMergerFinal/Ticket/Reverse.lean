module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Walk
import Mathlib.Tactic

/-! Relink the fresh event list in decreasing order. No descriptor or divider is rewritten. -/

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
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

def turn : Step R_tp 10 := .seqList [
  .read (port 0) 3 (port 1),.write (port 0) 3 token,
  .copy (port 0) token,.copy (port 1) (port 0)]

theorem turn_runs (cur : s.reg (port 0) = .ptr item.slot)
    (top : s.reg token = headE news) (lk : s.heap.lookup item.slot = some item.row) :
    ∃ t, (turn.toRoutine (port 27)).Runs s t 7 s.size ∧ Keep s t ∧
      t.heap = s.heap.insert item.slot (Emit.relink item news).row ∧
      t.reg (port 0) = item.row 3 ∧ t.reg token = .ptr item.slot := by
  let v := ((s.put (port 1) (item.row 3)).put token (.ptr item.slot)).put (port 0) (item.row 3)
  let t : State := ⟨v.reg,s.heap.insert item.slot (Emit.relink item news).row⟩
  have ex : turn.exec s = some t := by
    simp +decide [turn,Step.exec,Step.seqList,Store.put,cur,lk,top,t,v,Emit.relink]
  refine ⟨_,(Step.sound _ _ ex).1,?_,rfl,by simp [t,v,Store.put],
    by simp +decide [t,v,Store.put]⟩
  intro m diff
  simp only [v,t,reg_saved,Store.put,token,Function.update_of_ne (slots_ne
    (show m.val ≠ (Emit.source 3).val from fun eq => diff (Fin.ext eq))),Function.update_of_ne (apart _ _)]

theorem retie {pt : Bool × EventAt w τ} (mark : Stamped w τ g pt item)
    (keep : g'.lookup item.query.sep = g.lookup item.query.sep) :
    Stamped w τ g' pt (Emit.relink item news) := by
  obtain ⟨q,ok,eq,sym,rd⟩ := mark
  refine ⟨q,ok,?_,sym,keep.trans rd⟩
  simp only [Emit.relink,Function.update_self]
  rw [eq]
  funext i;fin_cases i <;> rfl

theorem id_dividers : dividers events ⊆ ids events := by
  intro i m
  exact (Refine.event_rows_perm events).symm.subset (List.mem_append_right _ m)

def reverseLoop : Machine := repeatWhileNeq (port 0) nilReg (port 27) (turn.toRoutine (port 27))

theorem reverseLoop_runs
    (prior : List.Forall₂ (Stamped w τ s.heap) marks old)
    (after_ : List.Forall₂ (Stamped w τ s.heap) rest news)
    (reg : Region s.heap base (ids old ++ ids news))
    (one : Chain s.heap old) (two : Chain s.heap news)
    (cur : s.reg (port 0) = headE old) (top : s.reg token = headE news)
    (nil : s.reg nilReg = .nil) :
    ∃ t, reverseLoop.Runs s t (9*old.length+1) s.size ∧ Keep s t ∧
      Buffer w τ base t (marks.reverse ++ rest) := by
  induction old generalizing marks s news rest with
  | nil =>
    cases prior
    exact ⟨s,whileNeq_done (cur.trans nil.symm),fun _ _ => rfl,news,top,reg,two,after_⟩
  | cons item old ih =>
    cases prior with
    | @cons pt _ marks _ mark tail =>
    obtain ⟨lk,sep,next_,more⟩ := one
    change s.reg (port 0) = .ptr item.slot at cur
    obtain ⟨v,step,sv,hp,ptr,token'⟩ := turn_runs cur top lk
    change Region s.heap base (item.slot :: item.query.sep :: (ids old ++ ids news)) at reg
    have nd := (List.nodup_cons.mp reg.unique).1
    have eq (i) (m : i ∈ item.query.sep :: (ids old ++ ids news)) :
        v.heap.lookup i = s.heap.lookup i := by
      rw [hp,Finmap.lookup_insert_of_ne _ (show i ≠ item.slot from fun eq => nd (eq ▸ m))]
    have left (i) (m : i ∈ ids old) := eq i (.tail _ (List.mem_append_left _ m))
    have right (i) (m : i ∈ ids news) := eq i (.tail _ (List.mem_append_right _ m))
    have keys : v.heap.keys = s.heap.keys := by
      rw [hp,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
        (Finmap.mem_of_lookup_eq_some lk))]
    have free := reg.free _ List.mem_cons_self
    have live := reg.update keys (fun i m => by
      rw [hp,Finmap.lookup_insert_of_ne _ (show i ≠ item.slot from fun eq => free (eq ▸ m))])
    have perm : Region v.heap base (ids old ++ ids (Emit.relink item news::news)) :=
      live.swap (xs:=[item.slot,item.query.sep]) (ys:=ids old) (zs:=ids news)
    have linked : Chain v.heap (Emit.relink item news::news) :=
      ⟨by rw [hp];exact Finmap.lookup_insert _,
        by simp +decide [Emit.relink,sep],by simp [Emit.relink],two.move right⟩
    have a := stamps_move tail (g':=v.heap) (fun i m _ rd => (left i (id_dividers m)).trans rd)
    have b := stamps_move after_ (g':=v.heap) (fun i m _ rd => (right i (id_dividers m)).trans rd)
    obtain ⟨t,run,bank,out⟩ := ih a (.cons (retie mark (eq _ List.mem_cons_self)) b)
      perm (more.move left) linked (ptr.trans next_) token' (sv.nil nil)
    have diff : s.reg (port 0) ≠ s.reg nilReg := by rw [cur,nil];simp
    have cap : v.size ≤ s.size := step.output_size
    rw [List.reverse_cons,List.append_assoc]
    exact ⟨_,(whileNeq_step diff step run).mono (by rw [List.length_cons];omega)
      (by omega),sv.trans bank,out⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
