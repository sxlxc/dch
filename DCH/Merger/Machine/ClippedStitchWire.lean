module

public import DCH.Merger.Machine.ClippedStitchWalk
import Mathlib.Tactic

/-! Reconnect both old wing heads and all retained middle samples.
Each step reads a single successor and executes the three bounded
field writes used by the public chain stitch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice

theorem Sample.live {h i p} (sample : Sample h i p) : i∈h.keys := by
  obtain ⟨_,_,x,_,_⟩ := sample
  exact Finmap.mem_of_lookup_eq_some (fetch x).choose_spec.1

private theorem tail_hull {h l p} {rows : List HullScan.Row} (hull : HullScan.HullRows h rows)
    (disjoint : ∀q∈rows,q.1∉l) : HullScan.HullRows (applyEdits h (rowEdits l p)) rows := by
  induction rows with
  | nil => trivial
  | cons q qs ih =>
    have same (f : Fin 9) (src : f=3 ∨ f=4 ∨ f=5 ∨ f=6) : read (applyEdits h (rowEdits l p)) q.1 f=read h q.1 f := by
      apply edit_frame;intro e here
      simp only [rowEdits,List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with rfl|rfl|rfl
      · exact .inl (disjoint q List.mem_cons_self)
      · exact .inr (by change f ≠ 1;rcases src with rfl|rfl|rfl|rfl <;> decide)
      · exact .inr (by change f ≠ 2;rcases src with rfl|rfl|rfl|rfl <;> decide)
    obtain ⟨v,at_,x,y,d⟩ := hull.1
    exact ⟨⟨v,at_,(same 3 (by simp)).trans x,(same 4 (by simp)).trans y,(same 5 (by simp)).trans d⟩,
      (same 6 (by simp)).trans hull.2.1,ih hull.2.2 (fun z mem => disjoint z (.tail _ mem))⟩

def wireFoot : Code := .seq (optionalWrite 164 6 148) (optionalWrite 148 1 164)

private theorem wire_foot (s : Mem) (l r : Option ℕ) (left : s.reg 164=name l) (right : s.reg 148=name r)
    (nil_ : s.reg 5=.nil) (liveL : ∀i∈l,i∈s.heap.keys) (liveR : ∀i∈r,i∈s.heap.keys) :
    wireFoot.exec s=some {s with heap:=applyEdits s.heap (lastEdits l r)} := by
  let t : Mem := {s with heap:=(Edit.mk l 6 (name r)).apply s.heap}
  have first : (optionalWrite 164 6 148).exec s=some t := by simpa only [t,right] using optional_exec (v:=148) (f:=6) left nil_ liveL
  have last := optional_exec (s:=t) (v:=164) (f:=1) (show t.reg 148=name r from right) nil_ (fun a m => by simpa [t] using liveR a m)
  simpa [wireFoot,Script.exec,first,t,lastEdits,applyEdits,left] using last

def wireStep : Code := .seq wireRow wireProbe
def wireLoop : Routine R F := .repeatWhile (.less 19 166) 5 (wireStep.code 5)
def wireCost (n : ℕ) := (wireStep.cost+2)*n+1

theorem wire_loop (s : Mem) (xs : List HullScan.Row) (l r : Option ℕ) (guard_ : Option HullScan.Row)
    (hull : HullScan.HullRows s.heap (xs++guard_.toList)) (check : Probed s xs guard_)
    (left : s.reg 164=name l) (right : s.reg 148=name r) (sync : guard_.isSome=r.isSome)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (liveL : ∀i∈l,i∈s.heap.keys) (liveR : ∀i∈r,i∈s.heap.keys)
    (unique : ((xs++guard_.toList).map Prod.fst).Nodup) (apart : ∀q∈xs++guard_.toList,q.1∉l) :
    ∃u v,wireLoop.Runs s u (wireCost xs.length) s.size ∧ wireFoot.exec u=some v ∧
      v.heap=applyEdits s.heap (stitch l r (xs.map Prod.fst)) ∧
      v.reg 164=name ((xs.map Prod.fst).getLast?.or l) ∧
      (∀j : Reg,j.val<160 → v.reg j=s.reg j) := by
  induction xs generalizing s l with
  | nil =>
    have off : (Comparison.less 19 166).target s=some false := by norm_num [Comparison.target,zero,check.flag]
    refine ⟨s,_,by simpa [wireLoop,wireCost] using (Routine.while_done (body:=wireStep.code 5) (reg:=5) off),
      wire_foot s l r left right nil_ liveL liveR,rfl,left,fun _ _ => rfl⟩
  | cons q qs ih =>
    have on_ : (Comparison.less 19 166).target s=some true := by norm_num [Comparison.target,zero,check.flag]
    obtain ⟨a,patch,updated,cur,prev,hold⟩ := wire_row s check.current (check.next q qs rfl) left nil_ hull.1.live liveL
    have small (j : Reg) (lo : j.val<160) : a.reg j=s.reg j :=
      hold j (fun eq => lo.ne (congrArg Fin.val eq)) (fun eq => by subst j;contradiction)
    have tail : HullScan.HullRows a.heap (qs++guard_.toList) := updated ▸ tail_hull hull.2.2 (fun p m => apart p (.tail _ m))
    obtain ⟨b,probe,same,active,held⟩ := wire_probe a qs guard_ r tail cur ((small _ (by decide)).trans right) sync ((small _ (by decide)).trans nil_)
    have low (j : Reg) (lo : j.val<160) : b.reg j=s.reg j :=
      (held j (fun eq => by subst j;contradiction) (fun eq => by subst j;contradiction)).trans (small j lo)
    have keys : b.heap.keys=s.heap.keys := by rw [same,updated,edits_keys]
    obtain ⟨new_,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨u,v,walk,finish,heap_,tip,ports⟩ := ih b (some q.1) (same ▸ tail) active
      ((held 164 (by decide) (by decide)).trans prev) ((low _ (by decide)).trans right)
      ((low _ (by decide)).trans nil_) ((low _ (by decide)).trans zero)
      (by intro i e;cases e;exact keys ▸ hull.1.live) (fun i m => keys ▸ liveR i m) rest
      (fun z mem eq => new_ ((Option.some.inj eq) ▸ List.mem_map_of_mem mem))
    have step : wireStep.exec s=some b := by simp only [wireStep,Script.exec,patch,probe,Option.bind_some]
    have execution := Routine.while_step on_ (wireStep.sound 5 step).1 walk
    have sz : b.size=s.size := congrArg Finset.card keys
    refine ⟨u,v,execution.mono ?_ (by rw [sz];simp),finish,?_,?_,fun j lo => (ports j lo).trans (low j lo)⟩
    · simp only [List.length_cons,wireCost,Nat.mul_add,Nat.mul_one];omega
    · simpa only [same,updated,stitch,List.map_cons,applyEdits,List.foldl_append] using heap_
    · cases qs with
      | nil => exact tip
      | cons h rest =>
        simp only [List.map_cons,List.getLast?_cons_cons] at tip ⊢
        rw [List.getLast?_cons] at tip ⊢
        exact tip

end DCH.Merger.Physical.PaperReplace.ClippedLookup
