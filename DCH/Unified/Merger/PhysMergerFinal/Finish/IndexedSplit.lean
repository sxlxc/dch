module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedRim
import Mathlib.Tactic

/-! Split the old padded hull around the pivot and lift source and base information through locator relabeling. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

open PerturbCmp
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {t : Params} {l r : Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point} {o : OwnerRec}
  {root : ℕ} {y : Data}
  {tab : IncidentTable} {i : IncidentRec}

open TieBookWrapper (values delivered winner)
open DCH.JoinDelete.Physical (Directory)
open Filter
variable {u' : Point → ℕ} {p : Point} {d : Directory} {G : Finset Point}
  {pre post xs : List Point} {side flip : Bool}

structure OldSlice (x : Data) (u : Point → ℕ) (p : Point) (pre post : List Point) where
  a : Loc
  b : Loc
  c : Loc
  d : Loc
  e : Loc
  f : Loc
  low : List Loc
  high : List Loc
  center : Loc
  sent : d.base = none
  shape : x.hull = ([a,b,c] ++ low) ++ center :: (high ++ [d,e,f])
  west : low.map Loc.addr = pre.map u
  east : high.map Loc.addr = post.map u
  hit : center.addr = u p

private theorem triple {xs : List Loc} {a b c : ℕ} (eq : xs.map Loc.addr = [a,b,c]) :
    ∃ i j k, xs = [i,j,k] ∧ i.addr = a := by
  have len : xs.length = 3 := by simpa using congrArg List.length eq
  match xs with
  | [i,j,k] => exact ⟨i,j,k,rfl,(List.cons.inj eq).1⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem old_slice (old : Logical x I H u) (nd : (x.hull.map Loc.addr).Nodup)
    (split : I.visible = pre ++ p :: post) : Nonempty (OldSlice x u p pre post) := by
  obtain ⟨a,b,c,d,e,f,sent,md,order⟩ := old.publicOrder
  rw [split,List.map_append,List.map_cons] at order
  obtain ⟨initial,tail,both,first,last⟩ := List.map_eq_append_iff.mp order
  obtain ⟨head,inside,main,start,body⟩ := List.map_eq_append_iff.mp first
  obtain ⟨low,rest,small,west,remain⟩ := List.map_eq_append_iff.mp body
  obtain ⟨i,j,k,rfl,_⟩ := triple start
  obtain ⟨q,s,t,rfl,qd⟩ := triple last
  cases rest with
  | nil => contradiction
  | cons center high =>
    have eq : x.hull = ([i,j,k] ++ low) ++ center :: (high ++ [q,s,t]) := by
      simp [both,main,small]
    have mq : q ∈ x.hull := by simp [eq]
    have same := List.inj_on_of_nodup_map nd mq md qd
    exact ⟨i,j,k,q,s,t,low,high,center,by rw [same];exact sent,eq,west,
      (List.cons.inj remain).2,(List.cons.inj remain).1⟩

def Survives (x y : Data) (gone : ℕ) : Prop :=
  ∀ v ∈ x.all, v.addr ≠ gone → ∃ w ∈ y.all, w.addr = v.addr ∧ w.point = v.point ∧ w.base = v.base

def Names (x : Data) (I : Inputs) (H : Finset Point) (u : Point → ℕ) : Prop :=
  ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I H p),
    v.point = real H (Tie.leader I H p) p ∧ v.addr = u p

theorem eval_public {v : Loc} (tag : v.point = real H (Tie.leader I H p) p) (t : Params) :
    v.eval t = winner t I H p := by
  rw [Loc.eval,tag,winner,Function.comp_apply,Tie.key]
  cases Tie.leader I H p <;> by_cases m : p ∈ H <;> simp [real,TaggedPoint.eval,Tie.mark,m]

theorem assign (edit : PerturbedEdit I H side p xs J G flip) (names : Names y J G u') :
    ∃ mid : List Loc, mid ⊆ y.all ∧ mid.map Loc.addr = (delivered I J p).map u' ∧
      ∀ t, mid.map (Loc.eval t) = (delivered I J p).map (winner t J G) := by
  obtain ⟨legal,eq⟩ := ordinaryEdit edit
  let ps := delivered I J p
  have each (z) (mem : z ∈ ps) : ∃ w ∈ y.all, w.addr = u' z ∧ ∀ t, w.eval t = winner t J G z := by
    obtain ⟨w,m,tag,addr⟩ := names _ (TieBookWrapper.delivered_mem legal eq _ mem)
    exact ⟨w,inAll m,addr,eval_public tag⟩
  suffices ∀ us : List Point, us ⊆ ps → ∃ mid : List Loc, mid ⊆ y.all ∧ mid.map Loc.addr = us.map u' ∧
      ∀ t, mid.map (Loc.eval t) = us.map (winner t J G) from this ps (List.Subset.refl _)
  intro us
  induction us with
  | nil => exact fun _ => ⟨[],List.nil_subset _,rfl,fun _ => rfl⟩
  | cons z zs ih =>
    intro sub
    obtain ⟨w,m,addr,ev⟩ := each z (sub List.mem_cons_self)
    obtain ⟨mid,sub,eq,all⟩ := ih (fun _ k => sub (.tail _ k))
    exact ⟨w::mid,List.cons_subset.mpr ⟨m,sub⟩,by simp [addr,eq],fun t => by simp [ev,all]⟩

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
