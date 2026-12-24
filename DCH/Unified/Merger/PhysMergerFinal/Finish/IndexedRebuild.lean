module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedSplit
import Mathlib.Tactic

/-! The mounted hull is the old list with the reported points substituted. The same sequence works for every sufficiently separated symbolic evaluation, including a leader switch at the pivot. -/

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

theorem Survives.mapper {n : ℕ} (ok : Survives x y n) :
    ∃ image : Loc → Loc, (∀ v ∈ x.all, v.addr ≠ n → image v ∈ y.all) ∧
      (∀ v, (image v).base = v.base) ∧
      (∀ vs : List Loc, (vs.map image).map Loc.addr = vs.map Loc.addr) ∧
      (∀ t (vs : List Loc), (vs.map image).map (Loc.eval t) = vs.map (Loc.eval t)) := by
  have along (v : Loc) : ∃ w : Loc, (v ∈ x.all → v.addr ≠ n → w ∈ y.all) ∧
      w.base = v.base ∧ w.addr = v.addr ∧ w.point = v.point := by
    by_cases live : v ∈ x.all ∧ v.addr ≠ n
    · obtain ⟨w,m,addr,pt,base⟩ := ok v live.1 live.2
      exact ⟨w,fun _ _ => m,base,addr,pt⟩
    exact ⟨v,fun m e => (live ⟨m,e⟩).elim,rfl,rfl,rfl⟩
  choose image spec using along
  refine ⟨image,fun v => (spec v).1,fun v => (spec v).2.1,?_,?_⟩
  · intro vs
    rw [List.map_map]
    exact List.map_inj_left.mpr (fun v _ => (spec v).2.2.1)
  intro t vs
  rw [List.map_map]
  exact List.map_inj_left.mpr (fun v _ => congrArg (TaggedPoint.eval t) (spec v).2.2.2)

def Updated (old y : Data) (z : Hull.Window) (d : Directory)
    (I J : Inputs) (H G : Finset Point) (p : Point) (u u' : Point → ℕ) : Prop :=
  y.hull ⊆ y.all ∧ RimRows I J p u u' y ∧
    Edited old y (u p) (Hull.ids (values d J G u') (delivered I J p)) ∧
    Interval z (values d J G u') (delivered I J p) y ∧
    ∀ᶠ t in levels, Arcs y I J H G p t

theorem rebuild (old : Logical x I H u) (graph : Graph x root h)
    (edit : PerturbedEdit I H side p xs J G flip)
    (aligned : ∃ l r, x.hull.map Loc.addr = l ++ z.pre :: u p :: z.post :: r)
    (survive : Survives x y (u p))
    (keep : ∀ q ∈ I.visible, q ≠ p → u' q = u q)
    (names : Names y J G u') (d : Directory) :
    ∃ out : List Loc, Updated x {y with hull := out} z d I J H G p u u' := by
  obtain ⟨pre,post,visible⟩ := List.append_of_mem edit.pivot.1
  obtain ⟨s⟩ := old_slice old graph.simple visible
  obtain ⟨image,lift,base,address,same⟩ := survive.mapper
  obtain ⟨mid,sub,ma,eval⟩ := assign edit names
  let left := [s.a,s.b,s.c] ++ s.low
  let right := s.high ++ [s.d,s.e,s.f]
  have shape : x.hull = left ++ s.center :: right := s.shape
  let out := left.map image ++ mid ++ right.map image
  let next : Data := {y with hull := out}
  have cut : x.hull.map Loc.addr = left.map Loc.addr ++ u p :: right.map Loc.addr := by
    rw [shape,List.map_append,List.map_cons,s.hit]
  have distinct := graph.simple
  rw [cut] at distinct
  obtain ⟨_,free,apart⟩ := List.nodup_append.mp distinct
  have center (t : Params) : s.center.eval t = winner t I H p := by
    obtain ⟨v,m,pt,addr⟩ := old.names p edit.pivot.1
    have nd := (List.nodup_cons.mp graph.unique).2
    simp only [List.nodup_append] at nd
    have hit := graph.hull (show s.center ∈ x.hull by simp [shape])
    have eq := List.inj_on_of_nodup_map nd.1.1.1.1 hit (inAll m) (s.hit.trans addr.symm)
    rw [eq]
    exact eval_public pt t
  have taken : Edited x next (u p) (Hull.ids (values d J G u') (delivered I J p)) := by
    refine ⟨_,_,cut,?_⟩
    change out.map Loc.addr = _ ++ (delivered I J p).map u' ++ _
    simp only [out,List.map_append,address,ma]
  refine ⟨out,?_,?_,taken,taken.interval graph.simple aligned,?_⟩
  · change out ⊆ y.all
    intro v m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
        exact lift _ (graph.hull (shape ▸ List.mem_append_left _ mw)) (fun eq =>
          apart _ (List.mem_map_of_mem mw) _ List.mem_cons_self eq)
      exact sub m
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact lift _ (graph.hull (shape ▸ List.mem_append_right _ (.tail _ mw))) (fun eq =>
      (List.nodup_cons.mp free).1 (List.mem_map.mpr ⟨_,mw,eq⟩))
  · have nodup : I.visible.Nodup :=
      (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
    rw [visible,List.nodup_append,List.nodup_cons] at nodup
    have kl : pre.map u' = pre.map u := List.map_inj_left.mpr fun q m =>
      keep q (visible ▸ List.mem_append_left _ m)
        (nodup.2.2 _ m _ List.mem_cons_self)
    have kr : post.map u' = post.map u := List.map_inj_left.mpr fun q m =>
      keep q (visible ▸ List.mem_append_right _ (.tail _ m))
        (fun e => nodup.2.1.1 (e ▸ m))
    refine ⟨image s.a,image s.b,image s.c,image s.d,image s.e,image s.f,
      s.low.map image,mid,s.high.map image,pre,post,visible,?_,(base s.d).trans s.sent,
      (address _).trans s.west,(address _).trans s.east,
      (address _).trans (s.west.trans kl.symm),(address _).trans (s.east.trans kr.symm),ma⟩
    change out = _
    simp [out,left,right]
  filter_upwards [old.cert] with t cert
  refine ⟨left.map image,mid,right.map image,rfl,?_,eval t⟩
  rw [same,same,←cert.hull,shape,List.map_append,List.map_cons,center]

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
