module

public import DCH.Unified.Merger.MergerInit.Classify
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep

open Machine Ray

def shift : Step 16 10 := .seq (.copy 0 1) (.copy 2 0)
def action := branch 13 14 bundle (lift (Routine.skip 16 10))
def iteration := seq prepare (seq action (lift (shift.toRoutine 15)))

def effort (c l r : Slider) (n : ℕ) :=
  (3*unitCost+predClock polyOrient+120)*n + unitCost*(c.front.length+l.front.length+r.front.length)+1

def remaining (c l r : Slider) (prev : Option TaggedPoint) (xs : List TaggedPoint)
    (ms : List Marker) := (Ray.trace l r (origins prev c xs)).reverse ++ ms

theorem seek_length (test) (c : Slider) : (seek test c).front.length ≤ c.front.length := by
  have len := (MarkerGap.readWhile_cost test c.front).1
  change (MarkerGap.readWhile test c.front).rest.length ≤ _
  omega

theorem shot_length (d p q c) : (shoot d p q c).2.front.length ≤ c.front.length := by
  cases q
  · exact le_rfl
  exact seek_length ..

private theorem budget (k o a b c x y z n : ℕ) (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c) :
    k*(a-x+1)+25+o+3+1+(k*(b-y+1)+25+(k*(c-z+1)+25)+25+1+1+3)+2+
        ((3*k+o+120)*n+k*(x+y+z)+1) ≤
      (3*k+o+120)*(n+1)+k*(a+b+c)+1 := by
  have le := congrArg (k * ·) (show (a-x+1)+(b-y+1)+(c-z+1)+(x+y+z) = a+b+c+3 by omega)
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm k 3] at le ⊢
  omega

variable {s : Mem} {f h : Rows 10} {ms : List Marker} {xs : List TaggedPoint}
    {c l r : Slider} {p : TaggedPoint} {prev : Option TaggedPoint}

theorem shift_runs (data : Data f h s ms) (ctx : Context s) (pt : point f (s.reg 0) p)
    (tail : Chain f (s.reg 2) xs) (pos : At f mid s c) (pair : Pair f s l r) :
    ∃ t, Run (lift (shift.toRoutine 15)) s t 3 s.size ∧ Live t f ms (some p) xs c l r := by
  let t := (s.put 1 (s.reg 0)).put 0 (s.reg 2)
  have ev : shift.exec s = some t := by simp +decide [shift,Step.exec,t,Store.put]
  refine ⟨t,bank (Step.sound _ _ ev).1,⟨h,data.keep rfl ?_ ?_⟩,?_,?_,⟨?_,?_⟩,
    ⟨⟨?_,?_⟩,⟨?_,?_⟩,pair.x,pair.y⟩,⟨?_,?_⟩⟩
  all_goals simp +decide [t,Store.put,Maybe,ctx.nil,ctx.lt]
  all_goals first | exact tail | exact pt | exact pos.prev | exact pos.cur | exact pair.a.prev |
      exact pair.a.cur | exact pair.b.prev | exact pair.b.cur

theorem iteration_runs (a : Live s f ms prev (p::xs) c l r) :
    ∃ t m z u v work, Run iteration s t work (s.size+4) ∧
      Live t f m (some p) xs z u v ∧
      remaining z u v (some p) xs m = remaining c l r prev (p::xs) ms ∧
      work+2+effort z u v xs.length ≤ effort c l r (xs.length+1) := by
  let z := advance p c
  obtain ⟨w,g,one,data,pt,back,tail,pos,pair,ctx,flag⟩ := prepare_runs a
  have step : ∃ t k m u v, Run action w t (shotCost l u+shotCost r v+25+1) (w.size+4) ∧
      Data f k t m ∧ Pair f t u v ∧ Preserve w t ∧
      remaining z u v (some p) xs m = remaining c l r prev (p::xs) ms ∧
      u.front.length ≤ l.front.length ∧ v.front.length ≤ r.front.length := by
    cases e : Ray.below p z with
    | false =>
      have eq : Ray.below p (advance p c) = false := e
      rw [eq] at flag
      refine ⟨w,g,ms,l,r,?_,data,pair,⟨fun _ _ => rfl,ctx⟩,?_,le_rfl,le_rfl⟩
      · unfold action
        exact (cond flag (bank (Routine.skip_runs w))).mono (by omega) (by omega)
      simp [remaining,origins,eq,z]
    | true =>
      have eq : Ray.below p (advance p c) = true := e
      rw [eq] at flag
      obtain ⟨t,k,two,b,out,kept⟩ := bundle_runs data pair ctx pt back tail.head
      refine ⟨t,k,_,_,_,?_,b,out,kept,?_,shot_length ..,shot_length ..⟩
      · unfold action
        exact (cond flag two).mono le_rfl (by omega)
      simp [remaining,origins,eq,z,Ray.trace]
  obtain ⟨t,k,m,u,v,two,b,out,kept,eq,le,lt⟩ := step
  obtain ⟨y,three,next⟩ := shift_runs b kept.ctx (p:=p) (xs:=xs) (c:=z)
    (by rw [kept.low _ (by decide)];exact pt) (by rw [kept.low _ (by decide)];exact tail)
    ⟨by rw [kept.low _ (by decide)];exact pos.prev,by rw [kept.low _ (by decide)];exact pos.cur⟩ out
  have sz := one.size
  have ty := two.size
  refine ⟨y,m,z,u,v,_,(one.then (two.then three)).mono le_rfl (by omega),next,eq,?_⟩
  exact budget unitCost (predClock polyOrient) _ _ _ _ _ _ _ (seek_length ..) le lt

end Sweep
end DCH.Unified.Merger.MergerInit
