module
public import DCH.Unified.Merger.DisjointCoreCreate.SelectedBound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate.Back
open PointerMachine DCH.Merger Overlay DCH.Unified.JoinDelete
open MergerInit DisjointCore Archive Anchors PerturbCmp
open TieBookWrapper (Mem Heap Split)
open scoped Classical

variable {x : Data} {d : Bool} {h : Heap} {p q : Loc} {slider : Ray.Slider}

theorem slider_hit (lane : Lane x h d) (tags : (x.lane d).map Loc.point = slider.all)
    (nonempty : x.lane d ≠ []) (nd : ((x.lane d).map Loc.point).Nodup) (p q : Loc) :
    ∃ a b n, Ray.answer p.point q.point slider = exitColumn p q a b ∧ HitLink h a b ∧
      Reaches h a (Payload.last (x.lane d)) n ∧ n < (x.lane d).length ∧
      a ∈ x.lane d ∧ ∀ v ∈ b, v ∈ x.lane d := by
  have cache {v} (m : v ∈ x.lane d) : cacheLink h v := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨_,_,_,_,_,_,rd⟩ := lane.cells _ hi
    exact ⟨_,rd,rfl⟩
  have reach {v : Loc} {xs ys : List Loc} (eq : x.lane d = xs ++ v::ys) :
      Reaches h v (Payload.last (x.lane d)) ys.length := by
    have run := walk (xs:=xs) (ys:=ys) (zs:=[]) (v:=v) lane nd (by simp [eq])
    simpa only [eq,List.append_assoc,List.singleton_append] using run
  obtain ⟨xs,ys,eq,l,r⟩ := List.map_eq_append_iff.mp tags
  have back : slider.back = xs.reverse.map Loc.point := by simp [List.map_reverse,l]
  unfold Ray.answer
  rw [back,← r]
  cases e : xs.reverse with
  | nil =>
    have emp : xs = [] := by simpa using e
    subst xs
    cases ys with
    | nil => exact (nonempty eq).elim
    | cons v ys =>
      have mem : v ∈ x.lane d := by simp [eq]
      exact ⟨v,none,ys.length,rfl,⟨cache mem,by simp⟩,reach eq,by simp [eq],mem,by simp⟩
  | cons v zs =>
    have cut : x.lane d = zs.reverse ++ v::ys := by
      have same : xs = zs.reverse ++ [v] := by simpa using congrArg List.reverse e
      simp [eq,same]
    have mem : v ∈ x.lane d := by simp [cut]
    have len : ys.length < (x.lane d).length := by rw [cut,List.length_append,List.length_cons];omega
    cases ys with
    | nil => exact ⟨v,none,0,rfl,⟨cache mem,by simp⟩,reach cut,len,mem,by simp⟩
    | cons w ys =>
      have pair : Bridge.Consecutive (x.lane d) v w := ⟨_,_,cut⟩
      refine ⟨v,some w,_,rfl,⟨cache mem,?_⟩,reach cut,len,mem,?_⟩
      · intro u hu;obtain rfl := Option.some.inj hu
        exact ⟨link lane pair,cache pair.mem.2⟩
      intro u hu;obtain rfl := Option.some.inj hu
      exact pair.mem.2

variable {S T U : Finset Point} {G : Finset Shortcut} {t : Params}
    {m : Marker} {hi : Bool} {c : PointCertificate S T G} {s : Mem}

theorem selected_from_slider (record : Origins.Retained s.heap (s.reg 1) m)
    (adj : Adjacent (upperVertices S) (p.eval t) (q.eval t))
    (origin : (endpoint hi p q).eval t = c.origin) (agree : Agrees U t m (.ofCertificate c))
    (col : (if hi then m.left else m.right) = Ray.answer p.point q.point slider)
    (lane : Lane x s.heap d) (tags : (x.lane d).map Loc.point = slider.all)
    (nonempty : x.lane d ≠ []) (nd : ((x.lane d).map Loc.point).Nodup)
    (cur : s.reg 0 = Payload.last (x.lane d))
    (l : s.reg 2 = .ptr p.addr) (r : s.reg 3 = .ptr q.addr)
    (lp : cacheLink s.heap p) (rq : cacheLink s.heap q) :
    ∃ u v g a b, (selectedBound hi).Runs s u (28*(x.lane d).length+89) (s.size+2) ∧
      Split u.heap g s.heap ∧ Bound (pointSpec hi p q (some a) b) v g ∧
      u.reg 0 = .ptr v.addr ∧ v.matches t hi (.selected c) ∧
      a ∈ x.lane d ∧ ∀ w ∈ b, w ∈ x.lane d := by
  obtain ⟨a,b,n,eq,link_,path,lt,ma,mb⟩ := slider_hit lane tags nonempty nd p q
  rw [← cur] at path
  obtain ⟨u,v,g,run,part,bound,ptr,match_⟩ :=
    selectedBound_runs record adj origin agree (col.trans eq) path link_ l r lp rq
  exact ⟨u,v,g,a,b,run.mono (by omega) le_rfl,part,bound,ptr,match_,ma,mb⟩

end DCH.Unified.Merger.DisjointCoreCreate.Back
