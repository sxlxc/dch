module
public import DCH.Unified.Merger.DisjointCoreBack.Rim
import Mathlib.Tactic

@[expose] public section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open DCH.Merger DisjointCore DisjointCoreBack DisjointCoreCreate PerturbCmp
open TieBookWrapper (delivered winner)

theorem rimRows_of_splice {old x : Data} {I J : Inputs} {p : Point}
    {u u' : Point → ℕ} {a b c d f g pivot : Loc} {l m r : List Loc} {pre post : List Point}
    (order : PublicOrder old.hull I u)
    (before : old.hull = [a,b,c] ++ (l ++ [pivot] ++ r) ++ [d,f,g])
    (after_ : x.hull = [a,b,c] ++ (l ++ m ++ r) ++ [d,f,g])
    (visible : I.visible = pre ++ p :: post)
    (sentinel : d.base = none) (leftLength : l.length = pre.length)
    (keepLeft : ∀ q ∈ pre, u' q = u q) (keepRight : ∀ q ∈ post, u' q = u q)
    (replacement : m.map Loc.addr = (delivered I J p).map u') : RimRows I J p u u' x := by
  obtain ⟨a',b',c',d',f',g',_,_,eq⟩ := order
  simp only [ids,before,visible,List.map_append,List.map_cons,List.map_nil] at eq
  have middle := List.append_inj_left'
    (List.append_inj_right (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq :
      [a.addr,b.addr,c.addr] ++ ((l.map Loc.addr ++ pivot.addr :: r.map Loc.addr) ++ [d.addr,f.addr,g.addr]) =
      [a'.addr,b'.addr,c'.addr] ++ ((pre.map u ++ u p :: post.map u) ++ [d'.addr,f'.addr,g'.addr]))
      (by simp))
    (by simp)
  obtain ⟨left,right⟩ := List.append_inj middle (by simpa using leftLength)
  have tail : r.map Loc.addr = post.map u := (List.cons.inj right).2
  exact ⟨a,b,c,d,f,g,l,m,r,pre,post,visible,after_,sentinel,left,tail,
    left.trans (List.map_inj_left.mpr keepLeft).symm,
    tail.trans (List.map_inj_left.mpr keepRight).symm,replacement⟩

theorem arcs_of_splice {old x : Data} {I J : Inputs} {K G : Finset Point} {p : Point}
    {t : Params} {pivot : Loc} {l m r : List Loc}
    (before : old.hull = l ++ pivot :: r) (after_ : x.hull = l ++ m ++ r)
    (visible : old.hull.map (Loc.eval t) = (painted t I K).visible)
    (center : pivot.eval t = winner t I K p)
    (replacement : m.map (Loc.eval t) = (delivered I J p).map (winner t J G)) :
    Arcs x I J K G p t := by
  exact ⟨l,m,r,after_,by simpa only [before,List.map_append,List.map_cons,center] using visible.symm,
    replacement⟩

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
