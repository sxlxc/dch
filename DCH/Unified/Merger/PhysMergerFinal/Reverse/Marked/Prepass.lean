module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Start
import Mathlib.Tactic

/-! Precompute both ray launch caches on the unmarked subsequence, charging only clipped columns. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup
open Refine MergerCharges
open FingerTree24Mut (Step)
open SymbolicApply
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {f g u o base h : Heap} {i n : ℕ} {r : TieBookWrapper.Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}
    {j : Refine.Job S T H} {js : List (Refine.Job S T H)}
open Index (Track sites top Retains AtVertex widths count volume)

theorem unit_runs (surf : Ribbon.Surface x (!sd) f τ T H) (map : RouteMap x sd τ (Ribbon.reps x (!sd) τ) ∅ f loc)
    (site : Site x sd τ f o loc j)
    (tr : Track f base o s g n) (list : Worklist o (sites (j::js)))
    (head : bankRegs s 0 = top (j::js)) (zero : bankRegs s 15 = .nil) :
    ∃ t h, unit.Runs s t (16 + j.z.inner.length * pivotCost + Ribbon.unitCost * (2*volume T H j.a.point.1 j.d.point.1 + 2) + 1)
        (s.size+j.z.inner.length) ∧ Track f base o t h (n+j.z.inner.length) ∧
      Retains x (!sd) τ (Ribbon.reps x (!sd) τ) ∅ f g h ∧ (∀ w ∈ j.z.inner, AtVertex x (!sd) τ (Ribbon.reps x (!sd) τ) ∅ h w) ∧
      bankRegs t 0 = top js ∧ bankRegs t 15 = .nil := by
  obtain ⟨v,stop,z,one,tv,span,tight,at_,last,cur,next,nil⟩ :=
    prepare_runs site tr list head zero
  obtain ⟨t,h,two,tt,keep,all,eq,out⟩ := across_runs map span tv at_ last nil cur tight
    site.ordered site.lane.subset site.inside site.dom
  have bound := Nat.mul_le_mul_left Ribbon.unitCost (surf.volume j.a.point.1 j.d.point.1)
  exact ⟨t,h,(Routine.seq_runs (port 27) one two).mono (by simp only [pivotCharge,volume] at bound ⊢;omega)
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right one.output_size _)),tt,keep,all,eq.trans next,out⟩


def Table (x : Data) (sd : Bool) (τ : Params) (h : Heap) (js : List (Refine.Job S T H)) :=
  ∀ j ∈ js, ∀ p ∈ j.z.inner, AtVertex x (!sd) τ (Ribbon.reps x (!sd) τ) ∅ h p

def bill (js : List (Refine.Job S T H)) :=
  count js * pivotCost + 2 * Ribbon.unitCost * widths js + js.length * (19 + 2 * Ribbon.unitCost) + 1

def runSites : Machine := repeatWhileNeq (high 0) (high 15) (port 27) unit

theorem runSites_runs (surf : Ribbon.Surface x (!sd) f τ T H) (map : RouteMap x sd τ (Ribbon.reps x (!sd) τ) ∅ f loc)
    (ok : ∀ j ∈ js, Site x sd τ f o loc j)
    (tr : Track f base o s g n) (list : Worklist o (sites js))
    (head : bankRegs s 0 = top js) (zero : bankRegs s 15 = .nil) :
    ∃ t h, runSites.Runs s t (bill js) (s.size+count js) ∧ Track f base o t h (n+count js) ∧
      Retains x (!sd) τ (Ribbon.reps x (!sd) τ) ∅ f g h ∧ Table x sd τ h js := by
  induction js generalizing s g n with
  | nil =>
    have eq : s.reg (high 0) = s.reg (high 15) :=
      (show bankRegs s 0 = .nil from head).trans zero.symm
    refine ⟨s,g,?_,tr,fun _ _ hit => hit,by simp [Table]⟩
    simpa [bill,widths,Index.count,Index.sites,runSites] using
      (whileNeq_done (g:=port 27) (body:=unit) eq)
  | cons j js ih =>
    obtain ⟨v,k,one,tv,first,mark,cur,nil⟩ :=
      unit_runs surf map (ok _ List.mem_cons_self) tr list head zero
    obtain ⟨t,h,two,tt,rest,last⟩ := ih (fun _ m => ok _ (.tail _ m)) tv list.2 cur nil
    have ne : s.reg (high 0) ≠ s.reg (high 15) := by
      change bankRegs s 0 ≠ bankRegs s 15
      change bankRegs s 0 = .ptr j.z.addr at head
      rw [head,zero];simp
    have len : count (j::js) = j.z.inner.length + count js := rfl
    refine ⟨t,h,(whileNeq_step ne one two).mono ?_ ?_,by rw [len,←Nat.add_assoc];exact tt,
      first.trans rest,?_⟩
    · simp only [bill,len,widths,List.map_cons,List.sum_cons,List.length_cons,
        Nat.mul_add,Nat.add_mul,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
      omega
    · rw [len]
      have := one.output_size
      omega
    intro i m w mw
    rcases List.mem_cons.mp m with rfl|m
    · exact rest _ (map.cache _ ((ok _ List.mem_cons_self).lane.subset mw)) (mark _ mw)
    exact last _ m _ mw

def start : Step R_tp 10 := .seq (.clear (high 15)) (.clear (high 5))
def scan : Machine := .seq (port 27) (start.toRoutine (port 27)) runSites

def pass : Refine.Code :=
  .seq (main (port 27))
    (Banks.feed (.skip _ _) (RegisterMap.program scan rayBank) (port 0) (rayBank (high 0)))
    (rCopy (Banks.right R_tp (R_win+R_tp) (rayBank (high 5))) (main (slot (cell 30))))

theorem scan_runs (surf : Ribbon.Surface x (!sd) f τ T H) (map : RouteMap x sd τ (Ribbon.reps x (!sd) τ) ∅ f loc)
    (ok : ∀ j ∈ js, Site x sd τ f o loc j) (list : Worklist o (sites js))
    (part : Split s.heap o base) (inc : CertRefine.Seed.Contains f base)
    (head : bankRegs s 0 = top js) :
    ∃ t h, scan.Runs s t (4+bill js) (s.size+count js) ∧ Track f base o t h (count js) ∧
      Table x sd τ h js := by
  let v := (s.put (high 15) .nil).put (high 5) .nil
  have one : (start.toRoutine (port 27)).Runs s v 3 s.size :=
    (Step.sound _ _ (show start.exec s = some v from rfl)).1
  have zero : bankRegs v 15 = .nil := by
    change v.reg (high 15) = _
    simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [v,Store.put]
  have cur : bankRegs v 0 = top js := by
    change v.reg (high 0) = _
    simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [v,Store.put]
    exact head
  have fresh : bankRegs v 5 = .nil := by
    change v.reg (high 5) = _
    simp [v,Store.put]
  have tr : Track f base o v f 0 := ⟨Index.Safe.refl _,base,part,by rw [fresh];exact .nil,inc⟩
  obtain ⟨t,h,two,track,_,tab⟩ := runSites_runs surf map ok tr list cur zero
  rw [Nat.zero_add] at track
  exact ⟨t,h,(Routine.seq_runs (port 27) one two).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),track,tab⟩

structure Prepared (x : Data) (sd : Bool) (τ : Params) (f base o : Heap)
    (s t : State) (js : List (Refine.Job S T H)) (g u : Heap) : Prop where
  keep : Index.Preserves s t
  safe : Index.Safe f g
  current : CertRefine.Seed.Contains g u
  layout : Split t.heap o u
  undo : Index.Log base u (saved t (cell 30)) (count js)

theorem pass_runs (surf : Ribbon.Surface x (!sd) f τ T H) (map : RouteMap x sd τ (Ribbon.reps x (!sd) τ) ∅ f loc)
    (ok : ∀ j ∈ js, Site x sd τ f o loc j) (list : Worklist o (sites js))
    (part : Split s.heap o base) (inc : CertRefine.Seed.Contains f base)
    (head : s.reg (port 0) = top js) (a : Scratch) :
    ∃ t b g u, pass.Runs (packed s a) (packed t b) (9+bill js) (s.size+count js) ∧
      Prepared x sd τ f base o s t js g u ∧ Table x sd τ g js := by
  let init := Store.put (⟨a,s.heap⟩ : Store (R_win+R_tp) 10) (rayBank (high 0)) (s.reg (port 0))
  let v := RegisterMap.gather rayBank init
  have hd : bankRegs v 0 = top js := by
    change v.reg (high 0) = _
    simp [v,init,RegisterMap.gather,Store.put,head]
  obtain ⟨t,g,go,⟨safe,u,part',log,sub⟩,tab⟩ := scan_runs (s:=v) surf map ok list part inc hd
  let b := (RegisterMap.store rayBank init.reg t).reg
  have rb : b (rayBank (high 5)) = bankRegs t 5 := RegisterMap.inside rayBank init.reg t.reg _
  have step := RegisterMap.runs scan rayBank init.reg go
  unfold v at step
  rw [RegisterMap.store_gather] at step
  have call := Banks.feed_runs (port 0) (rayBank (high 0)) (Routine.skip_runs s) step
  let after : State := (⟨s.reg,t.heap⟩ : State).put (slot (cell 30)) (bankRegs t 5)
  have copy := rCopy_runs (Banks.store s.reg b t.heap)
    (Banks.right R_tp (R_win+R_tp) (rayBank (high 5))) (main (slot (cell 30)))
  rw [Banks.right_reg,rb,main,Banks.put_left] at copy
  have k : saved after (cell 30) = bankRegs t 5 := by simp [reg_saved,after,Store.put]
  refine ⟨after,b,g,u,(Routine.seq_runs (main (port 27)) call copy).mono ?_ ?_,
    ⟨⟨?_,?_⟩,safe,sub,part',by rw [k];exact log⟩,tab⟩
  · omega
  · exact max_le (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl)) go.output_size
  · simp +decide [after,Store.put]
  intro j d
  simp only [reg_saved,after,Store.put,Function.update_of_ne (slots_ne (Fin.val_ne_of_ne d))]


end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
