module
public import DCH.Unified.Merger.SpineFront.Footprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)

/-- The lane permits an implicit reference only between two marked neighbors. -/
def Sheltered (lane : List Loc) (v : Loc) :=
  ∃ pre w z post, lane = pre ++ w::v::z::post ∧
    w.shortcut ≠ none ∧ v.shortcut ≠ none ∧ z.shortcut ≠ none ∧
    w.shortcut = v.shortcut ∧ z.shortcut = v.shortcut

theorem lane_cut {lane left right pre post : List Loc} {v : Loc}
    (nd : lane.Nodup) (one : lane = left ++ v::right) (two : lane = pre ++ v::post) :
    left = pre ∧ right = post := by
  have idx {l r : List Loc} (eq : lane = l ++ v::r) : lane.idxOf v = l.length := by
    rw [eq] at nd ⊢
    have free : v ∉ l := fun hit => (List.nodup_append.mp nd).2.2 _ hit _ List.mem_cons_self rfl
    simp [List.idxOf_append,free]
  obtain ⟨l,r⟩ := List.append_inj (one.symm.trans two) ((idx one).symm.trans (idx two))
  exact ⟨l,(List.cons.inj r).2⟩

theorem Sheltered.neighbors {lane left right : List Loc} {v : Loc}
    (safe : Sheltered lane v) (nd : lane.Nodup) (eq : lane = left ++ v::right) :
    v.shortcut ≠ none ∧ ∃ w z, left.getLast? = some w ∧ right.head? = some z ∧
      w.shortcut ≠ none ∧ z.shortcut ≠ none ∧
      w.shortcut = v.shortcut ∧ z.shortcut = v.shortcut := by
  obtain ⟨pre,w,z,tail,pos,l,c,r⟩ := safe
  obtain ⟨rfl,rfl⟩ := lane_cut nd (left:=pre ++ [w]) (right:=z::tail) (by simp [pos]) eq
  exact ⟨c,w,z,List.getLast?_concat,rfl,l,r⟩

theorem Sheltered.replace {lane pre tail : List Loc} {v pivot : Loc}
    (safe : Sheltered lane v) (nd : lane.Nodup)
    (old : lane = pre ++ lo :: pivot :: hi :: tail)
    (off : v ∉ [lo,pivot,hi]) (vs : List Loc) :
    Sheltered ((pre ++ [lo]) ++ vs ++ hi :: tail) v := by
  obtain ⟨left,w,z,right,pos,fw,fv,fz⟩ := safe
  have atP : lane = (pre ++ [lo]) ++ pivot :: hi :: tail := by simp [old]
  have wn : w ≠ pivot := by
    rintro rfl
    exact off (by simp [(List.cons.inj (lane_cut nd pos atP).2).1])
  have zn : z ≠ pivot := by
    rintro rfl
    have lc := (lane_cut nd (left:=left ++ [w,v]) (right:=right) (by simp [pos]) atP).1
    have key : v = lo := by simpa using congrArg List.getLast? lc
    exact off (by simp [key])
  have vn : v ≠ pivot := fun e => off (by simp [e])
  let f (w : Loc) := if w = pivot then vs else [w]
  have keep (zs : List Loc) (ne : pivot ∉ zs) : zs.flatMap f = zs := by
    induction zs with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.mem_cons,not_or] at ne
      obtain ⟨n,m⟩ := ne
      simp [f,Ne.symm n,show rest.flatMap (fun w => if w = pivot then vs else [w]) = rest from ih m]
  have newlane : lane.flatMap f = (pre ++ [lo]) ++ vs ++ hi :: tail := by
    rw [atP] at nd ⊢
    obtain ⟨_,n,d⟩ := List.nodup_append.mp nd
    rw [List.flatMap_append,List.flatMap_cons,keep _ (fun m => d _ m _ List.mem_cons_self rfl),
      keep _ (List.nodup_cons.mp n).1]
    simp [f]
  refine ⟨left.flatMap f,w,z,right.flatMap f,?_,fw,fv,fz⟩
  rw [←newlane,pos,List.flatMap_append,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
  simp [f,wn,vn,zn]

theorem PostSlab.sheltered {before : Heap} {m : ArchivePath.State}
    (post : PostSlab root I J K G u b flip p xs h f m owned before x a lo hi rows l r)
    (model : Forecast x data I J K G b flip a lo hi xs vs)
    {d : Bool} {v : Loc} (side : v.side = d) (hit : MaskedAt x h v) :
    Sheltered (data.lane d) v := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨mv,⟨e,pre,w,y,z,tail,pos,addr,fw,fy,fz⟩,mark⟩ := hit
  have my : y ∈ x.lane e := by simp [pos]
  have same : y = v := by
    by_contra ne
    exact ((live.graph.separate (inAll my) mv).2 ne).1 addr
  subst y
  subst d
  rw [lane_side live.graph my]
  have safe : Sheltered (x.lane e) v := ⟨pre,w,z,tail,pos,fw,fy,fz⟩
  by_cases eq : e = b
  · subst e
    obtain ⟨pr,tl,old,now⟩ := model.span
    rw [now]
    exact safe.replace (lane_nodup live.graph b) old (fun i => post.decoded _ i mark) _
  have other : e = !b := by cases e <;> cases b <;> first | rfl | contradiction
  rw [other,model.other,←other]
  exact safe

end DCH.Unified.Merger.SpineFront
