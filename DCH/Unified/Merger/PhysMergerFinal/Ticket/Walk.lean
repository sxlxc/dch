module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Dispatch
import Mathlib.Tactic

/-! A right-to-left read of the entire reverse sheet creates tickets in the opposite direction. -/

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

def walk : Machine := repeatWhileNeq (port 0) nilReg (port 27) round

theorem walk_runs {bs : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
    (ctx : Nonempty (Stage2Input τ (frontSource w.post)))
    (rep : Second.Repaired bands) (sub : bs ⊆ bands)
    (inc : Contains w.ext base)
    (a : Buffer w τ base s marks) (nil : s.reg nilReg = .nil)
    (cur : s.reg (port 0) = Reverse.cur es) (rows : Links base es)
    (live : ∀ en ∈ es, Entry.live w.data (!b) base en ∧ en.ids.Nodup)
    (fit : bs.Forall₂ (Fits τ) es) (search : Bool → Update.Query) :
    ∃ t, walk.Runs s t (162*es.length+1) (s.size+4*es.length) ∧ Keep s t ∧
      Buffer w τ base t ((bs.flatMap ends).reverse ++ marks) := by
  induction fit generalizing s marks with
  | nil =>
    exact ⟨s,whileNeq_done (cur.trans nil.symm),fun _ _ => rfl,a⟩
  | @cons band en bs es fit _ ih =>
    obtain ⟨row,tail⟩ := rows
    obtain ⟨read,nd⟩ := live en List.mem_cons_self
    change s.reg (port 0) = .ptr en.addr at cur
    obtain ⟨v,run,sv,next_,out⟩ := round_runs ctx rep (sub List.mem_cons_self) inc a nil
      cur row read nd fit search
    obtain ⟨t,rest,bk,more⟩ := ih (fun _ m => sub (.tail _ m)) out (sv.nil nil)
      next_ tail (fun _ m => live _ (.tail _ m))
    have ne : s.reg (port 0) ≠ s.reg nilReg := by rw [cur,nil];simp
    have le : v.size ≤ s.size+4 := run.output_size
    refine ⟨_,(whileNeq_step ne run rest).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),sv.trans bk,?_⟩
    rw [List.flatMap_cons,List.reverse_append,List.append_assoc]
    exact more

def start : Step R_tp 10 := .copy (slot (arg 3)) (port 0)
def traverse : Machine := .seq (port 27) (start.toRoutine (port 27)) walk

theorem traverse_runs
    (ctx : Nonempty (Stage2Input τ (frontSource w.post)))
    (rep : Second.Repaired bands)
    (sheet : Sheet w.data (!b) (w.ext ∪ f) s.heap es)
    (fit : bands.reverse.Forall₂ (Fits τ) es)
    (nil : s.reg nilReg = .nil) (empty : s.reg token = .nil)
    (top : saved s (arg 3) = Reverse.cur es) (search : Bool → Update.Query) :
    ∃ t, traverse.Runs s t (162*es.length+3) (s.size+4*es.length) ∧ Keep s t ∧
      Buffer w τ s.heap t (bands.reverse.flatMap ends).reverse := by
  let u := s.put (port 0) (Reverse.cur es)
  have ex : start.exec s = some u := by simp [start,Step.exec,u,reg_saved] at top ⊢;rw [top]
  have one : (start.toRoutine (port 27)).Runs s u 1 s.size := (Step.sound _ _ ex).1
  have bank : saved u = saved s := by funext j;simp [reg_saved,u,Store.put,apart]
  have buf : Buffer w τ s.heap s [] :=
    ⟨[],empty,⟨by simp [ids],by simp [ids],by simp [ids],fun _ _ lk => lk⟩,trivial,.nil⟩
  have inc : Contains w.ext s.heap := fun _ _ lk => sheet.rows.keep _ _ (TieBookWrapper.leftRead lk)
  have live (e : Entry) (m : e ∈ es) : e.live w.data (!b) s.heap ∧ e.ids.Nodup := by
    obtain ⟨l,r,rfl⟩ := List.append_of_mem m
    have nd := sheet.rows.unique
    rw [List.flatMap_append,List.flatMap_cons] at nd
    exact ⟨sheet.live _ m,(List.nodup_append.mp (List.nodup_append.mp nd).2.1).1⟩
  obtain ⟨t,go,sv,out⟩ := walk_runs ctx rep (fun _ m => List.mem_reverse.mp m) inc
    (buf.move (v:=u) rfl bank) ((congrFun bank (arg 9)).trans nil) (by simp [u,Store.put])
    sheet.links live fit search
  rw [List.append_nil] at out
  have sz : u.size = s.size := rfl
  exact ⟨_,(Routine.seq_runs _ one go).mono (by omega) (by omega),
    fun _ n => (sv _ n).trans (congrFun bank _),out⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
