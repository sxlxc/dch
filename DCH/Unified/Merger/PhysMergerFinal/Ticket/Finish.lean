module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Reverse
import Mathlib.Tactic

/-! Separate the divider allocation from both the event rows and the preserved sheet. -/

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

def orient : Step R_tp 10 := .seq (.copy token (port 0)) (.clear token)
def flipLog : Machine := .seq (port 27) (orient.toRoutine (port 27)) reverseLoop

theorem flipLog_runs (a : Buffer w τ base s marks.reverse) (nil : s.reg nilReg = .nil) :
    ∃ t, flipLog.Runs s t (9*marks.length+5) s.size ∧ Keep s t ∧ Buffer w τ base t marks := by
  let v := (s.put (port 0) (s.reg token)).put token .nil
  have ex : orient.exec s = some v := by simp [orient,Step.exec,v]
  have step : (orient.toRoutine (port 27)).Runs s v 3 s.size := (Step.sound _ _ ex).1
  have bank : Keep s v := by
    intro m diff
    simp only [v,reg_saved,Store.put,token,Function.update_of_ne (slots_ne
      (show m.val ≠ (Emit.source 3).val from fun eq => diff (Fin.ext eq))),Function.update_of_ne (apart _ _)]
  obtain ⟨events,ptr,reg,chain,prior⟩ := a
  have len := prior.length_eq
  rw [List.length_reverse] at len
  obtain ⟨t,run,sv,out⟩ := reverseLoop_runs (s:=v) (base:=base) (news:=[]) prior .nil
    (by rw [show ids [] = [] by rfl,List.append_nil];exact reg) chain trivial
    (by simp +decide [v,Store.put,ptr]) (by simp [v,Store.put];rfl) (bank.nil nil)
  rw [List.reverse_reverse,List.append_nil] at out
  have sz : v.size = s.size := rfl
  exact ⟨_,(Routine.seq_runs _ step run).mono (by omega) (by omega),bank.trans sv,out⟩

theorem finish_with {init : State} {high low : List (Mark w τ)}
    (east : Fringe w τ true high) (west : Fringe w τ false low)
    (sheet : Sheet w.data (!b) (w.ext ∪ f) base es)
    (buf : Buffer w τ base v (high ++ bands.reverse.flatMap ends ++ low)) (sv : Keep init v) :
    ∃ raw div, Output w τ init v es bands raw div ∧
      (high ++ bands.reverse.flatMap ends ++ low).Forall₂ (Stamped w τ div) raw := by
  obtain ⟨events,top,reg,link,stamps⟩ := buf
  have log := link.log reg
  have rows := reg.perm (Refine.event_rows_perm events)
  have all := (rows.compose sheet.rows).move
  obtain ⟨rack,entries,rows'⟩ := all.partition
  have log' : Contact.Log rack events := by
    apply (chain_of_log log (fun i m => (link.live m).2) ?_).log (rows'.perm (Refine.event_rows_perm events).symm)
    intro e m
    have mem := (rows'.domain e.slot).mpr (.inl (List.mem_append_left _ (List.mem_map_of_mem m)))
    exact (Refine.projected entries _ mem).trans (log.live _ m)
  obtain ⟨rest,slots,boxes⟩ := Contact.Log.prefix_split (prior:=[])
    (by rw [List.append_nil];exact log') rows'
  obtain ⟨div,partition,keys⟩ := boxes.split
  have sh : Sheet w.data (!b) rack v.heap es := by
    apply sheet_move sheet entries
    intro i m
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((sheet.rows.domain i).mpr (.inl m))
    exact (reg.keep _ _ rd).trans rd.symm
  have st : List.Forall₂ (Stamped w τ div) (high ++ bands.reverse.flatMap ends ++ low) events := by
    apply stamps_move stamps
    intro i mem r rd
    have m : i ∈ div := by rw [←Finmap.mem_keys,keys,List.mem_toFinset];exact mem
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact lk.trans ((entries.keep _ _ ((swapSplit slots).read (partition.read lk))).symm.trans rd)
  rw [partition.eq] at slots
  have eq : rack = Refinement.rack w events div := slots.eq
  subst rack
  exact ⟨events,div,⟨sv,log,top,⟨rfl,partition.sep⟩,keys,boxes.unique,slots,sh,high,low,east,west,st⟩,st⟩

theorem finish {init : State}
    (sheet : Sheet w.data (!b) (w.ext ∪ f) base es)
    (buf : Buffer w τ base v (bands.reverse.flatMap ends)) (sv : Keep init v) :
    ∃ raw div, Output w τ init v es bands raw div := by
  obtain ⟨raw,div,out,_⟩ := finish_with (bands:=bands) (fringe_empty ..) (fringe_empty ..) sheet (by simpa using buf) sv
  exact ⟨raw,div,out⟩

theorem ends_bound {S T : Finset Point} {H : Finset Shortcut} (bs : List (SiteBand S T H)) :
    (bs.flatMap ends).length ≤ 2*bs.length := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    have cap : (ends b).length ≤ 2 := by
      cases b with
      | ordinary => exact Nat.zero_le _
      | reversed l r => cases l <;> cases r <;> simp [ends,endAt]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
