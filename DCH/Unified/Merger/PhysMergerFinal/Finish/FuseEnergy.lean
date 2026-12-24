module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActions
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRate
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000

open Chord AdjacentRun
variable {I : Params → Inputs} {root ticks : ℕ} {h g k : Heap} {x dst : Data}
  {d : Bool} {c : Cut} {t : Mem} {cs gone : List Cut} {vs pre tail us : List Loc}
  {js : List Job} {j : Job}

theorem jobs_le (ss : List SiteData) : (jobs ss).length ≤ 2 * ss.length := by
  induction ss with
  | nil => simp [jobs]
  | cons z zs ih =>
    have h : (extra z zs).length ≤ 1 := by cases zs <;> simp [extra]; split <;> simp
    rw [jobs,List.length_cons,List.length_append,List.length_cons]
    omega

theorem all_split (lane : x.lane d = pre ++ vs ++ tail) :
    ∃ ps qs, x.all = ps ++ vs ++ qs := by
  cases d
  · exact ⟨pre,tail ++ x.lane true,by simp [Data.all,lane]⟩
  exact ⟨x.lane false ++ pre,tail,by simp [Data.all,lane]⟩

theorem cleared_all (x : Data) (d : Bool) (vs : List Loc) (cs : List Cut) :
    (cleared x d cs vs).all = x.all.map (wipe vs) := by
  rw [Data.all,Data.all,List.map_append]
  rfl

theorem wipe_interval (st : Chord.State x root h)
    (seq : x.all = pre ++ vs ++ tail) :
    x.all.map (wipe vs) = pre ++ vs.map (wipe vs) ++ tail := by
  have nd : (x.all.map Loc.addr).Nodup := by
    have all_ := (List.nodup_cons.mp st.unique).2
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp all_).1).1).1).1
  rw [seq,List.map_append,List.map_append] at nd ⊢
  obtain ⟨l,_,right⟩ := List.nodup_append.mp nd
  have left := (List.nodup_append.mp l).2.2
  have fixed (xs : List Loc) (off : ∀ v ∈ xs, v.addr ∉ vs.map Loc.addr) :
      xs.map (wipe vs) = xs := by
    conv => rhs;rw [←List.map_id xs]
    exact List.map_congr_left fun v mv => by simp [wipe,off v mv]
  rw [fixed pre (fun _ m h => left _ (List.mem_map_of_mem m) _ h rfl),
    fixed tail (fun _ m h => right _ (List.mem_append_right _ h) _ (List.mem_map_of_mem m) rfl)]

theorem cover_list (i : ℕ) (vs : List Loc) :
    visibleInside (vs.map (paint i vs)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro v mv
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp mv
  simp [paint,List.mem_map_of_mem m]

theorem cover_mono (i : ℕ) (vs ws : List Loc) :
    (visibleInside (ws.map (paint i vs))).length ≤ (visibleInside ws).length := by
  induction ws with
  | nil => exact le_rfl
  | cons u us ih =>
    simp only [visibleInside,List.map_cons,List.filter_cons,paint] at *
    by_cases m : u.addr ∈ vs.map Loc.addr
    · simp only [ite_eq_left m,Option.isNone_some,Bool.false_eq_true,ite_false]
      split <;> (try simp only [List.length_cons]) <;> omega
    rw [ite_eq_right m]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem visible_append (as bs : List Loc) :
    (visibleInside (as ++ bs)).length = (visibleInside as).length + (visibleInside bs).length := by
  simp [visibleInside,List.filter_append]

theorem visible_budget (st : Chord.State x root h)
    (seq : x.all = pre ++ vs ++ tail)
    (ins : Installed (cleared x d cs vs) dst k g root d vs t) :
    (visibleInside vs).length + (visibleInside dst.all).length ≤
      (visibleInside x.all).length + 2 := by
  have total := (cleared_all x d vs cs).trans (wipe_interval st seq)
  rcases ins.born with ⟨few,rfl,_⟩|⟨l,mid,r,c,_,eq,_,_,rfl,_⟩
  · have short : (visibleInside (vs.map (wipe vs))).length ≤ 2 :=
      (List.length_filter_le ..).trans ((List.length_map ..).trans_le few)
    rw [total,seq]
    simp only [visible_append]
    omega
  have keep : (result (cleared x d cs vs) d ((cleared x d cs vs).cuts d) c
      (mid.map (wipe vs))).all =
      (cleared x d cs vs).all.map (paint c.addr (mid.map (wipe vs))) := by
    rw [result,Chord.all_]; rfl
  rw [keep,total,seq]
  generalize w : wipe vs = transform
  rw [eq,List.map_append (f:=transform),List.map_cons (f:=transform)]
  have main : (visibleInside (((transform l :: mid.map transform) ++ [transform r]).map
      (paint c.addr (mid.map transform)))).length ≤ 2 := by
    let f := paint c.addr (mid.map transform)
    have form : (transform l :: mid.map transform) ++ [transform r] =
        [transform l] ++ mid.map transform ++ [transform r] := rfl
    rw [form,List.map_append,List.map_append,visible_append,visible_append,cover_list]
    have one (v : Loc) : (visibleInside ([v].map f)).length ≤ 1 := List.length_filter_le ..
    exact Nat.add_le_add ((Nat.add_zero _).trans_le (one _)) (one _)
  change _ + (visibleInside ((pre ++ ((transform l :: mid.map transform) ++ [transform r]) ++ tail).map
    (paint c.addr (mid.map transform)))).length ≤ _
  rw [List.map_append,List.map_append]
  simp only [visible_append]
  have l' := cover_mono c.addr (mid.map transform) pre
  have r' := cover_mono c.addr (mid.map transform) tail
  omega

def cutCount (x : Data) := (x.cuts false).length + (x.cuts true).length

theorem cut_budget (order : (gone ++ cs).Perm (x.cuts d))
    (ins : Installed (cleared x d cs vs) dst k g root d vs t) :
    gone.length + cutCount dst ≤ cutCount x + 1 := by
  have len := order.length_eq
  rw [List.length_append] at len
  rcases ins.born with ⟨_,rfl,_⟩|⟨_,mid,_,c,_,_,_,_,rfl,_⟩ <;>
    cases d <;> simp [cutCount,result,augment,discard,cleared_cuts] <;> omega

theorem AdjacentRun.Processed.energy_bound (p : Processed x h root d vs dst g t gone)
    (lane : x.lane d = pre ++ vs ++ tail) :
    fee vs gone + energy dst ≤ energy x + 4 := by
  rcases p.trace with ⟨rfl,rfl,rfl,_⟩|⟨cs,k,m,strip,ins⟩
  · simp [fee,visibleInside];omega
  obtain ⟨ps,qs,eq⟩ := all_split lane
  obtain ⟨_,fr,_⟩ := strip.trace
  have hull := visible_budget fr.state eq ins
  have cuts := cut_budget fr.order ins
  have split (z) : energy z = (visibleInside z.all).length + cutCount z := Nat.add_assoc ..
  rw [split dst,split x,fee]
  omega

theorem Action.energy_bound (step : Action I root j x h dst g ticks) :
    ticks + energy dst ≤ energy x + 4 := by
  obtain ⟨_,_,_,_,_,_,lane,_,p,rfl,rfl⟩ := step
  exact p.energy_bound lane

theorem Actions.energy_bound (steps : Actions I root js x h dst g ticks) :
    ticks + energy dst ≤ energy x + 4 * js.length := by
  induction steps with
  | nil => simp
  | cons head _ ih =>
    have one := head.energy_bound
    rw [List.length_cons]
    omega

theorem Actions.cost {ss : List SiteData} (steps : Actions I root (jobs ss) x h dst g ticks) :
    ticks + energy dst ≤ energy x + 8 * ss.length := by
  have n := jobs_le ss
  have bound := steps.energy_bound
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
