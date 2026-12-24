module
public import DCH.Unified.Merger.DisjointCoreFront.OwnerLinks
public import DCH.Merger.PublishArc
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore PerturbCmp
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {r i j : ℕ}
  {h : Heap} {p : Point} {v : Loc} {t : Params} {b d : Bool} {o : OwnerRec}

theorem public_mem_hull (g : Graph x r h) (l : Logical x I H u) (m : v ∈ x.all)
    (vis : p ∈ I.visible) (eq : v.addr = u p) : v ∈ x.hull := by
  obtain ⟨a,c,e,w,y,z,_,_,ord⟩ := l.publicOrder
  have mem : v.addr ∈ x.hull.map Loc.addr := by
    rw [ord,eq]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem vis))
  obtain ⟨q,n,addr⟩ := List.mem_map.mp mem
  have nd := (List.nodup_cons.mp g.unique).2
  have first := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have simple := (List.nodup_append.mp (List.nodup_append.mp first).1).1
  exact (List.inj_on_of_nodup_map simple (g.hull n) m addr) ▸ n

private theorem on_side (g : Graph x r h) (c : Certificate t J x) (m : v ∈ x.all) :
    v.eval t ∈ (J.side v.side).toFinset := by
  obtain ⟨_,_,hit,_⟩ := locate_node g m
  rw [List.mem_toFinset,← (c.directions _).source]
  exact List.mem_map_of_mem (List.mem_of_getElem? hit)

private theorem exposed_source (g : Graph x r h) (c : Certificate t J x)
    (can : o.canonical t J) (edge : ∃ pre post, x.hull = pre ++ o.left :: o.right :: post)
    (seen : o.src d ∈ x.hull) : (o.src d).eval t = (o.dst d).eval t := by
  obtain ⟨pre,post,eq⟩ := edge
  have cut : UpperChain J.points = (pre.map (Loc.eval t) ++ [o.left.eval t]) ++
      o.right.eval t :: post.map (Loc.eval t) := by
    change J.visible = _
    simp [← c.hull,eq]
  have adj := Publish.previous_of_cut cut
  rw [List.getLast?_concat] at adj
  change Adjacent (upperVertices J.points) (o.left.eval t) (o.right.eval t) at adj
  have both : (J.side o.left.side).toFinset ∪ (J.side o.right.side).toFinset = J.points := by
    rw [can.1]
    cases o.left.side <;> simp [Inputs.side,Inputs.points,Finset.union_comm]
  have left := on_side g c (v:=o.left) (g.hull (by simp [eq]))
  have right := on_side g c (v:=o.right) (g.hull (by simp [eq]))
  obtain ⟨_,_,la,ab,br,_⟩ := can.2.sources (by rw [both];exact adj) left right
  have live : (o.src d).eval t ∈ upperVertices J.points := mem_upperChain.mp
    (show (o.src d).eval t ∈ J.visible by rw [← c.hull];exact List.mem_map_of_mem seen)
  cases d
  · exact upperVertex_x_injective live adj.1 (la.antisymm'
      (le_of_not_gt fun gt => (ab.trans_le br).not_ge (adj.2.2.2 _ live gt)))
  exact upperVertex_x_injective live adj.2.1 (br.antisymm (adj.2.2.2 _ live (la.trans_lt ab)))

/-- A nontrivial bypass starts strictly inside a mixed hull edge.
In particular, a visible pivot never has outgoing bypasses to retire. -/
theorem no_outgoing (g : Graph x r h) (l : Logical x I H u)
    (idx : (x.lane b)[i]? = some v) (vis : v ∈ x.hull) (d : Bool) :
    x.jump b i d = none := by
  by_contra ne
  obtain ⟨k,hit⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨z,m,o,n,_,edge,_,src,dst⟩ := l.bypasses b i d k hit
  obtain ⟨t,pad,c,_⟩ := l.geometry.exists
  have seen : o.src d ∈ x.hull := (Option.some.inj (idx.symm.trans src)) ▸ vis
  have same := exposed_source g c (c.sources z m o n) edge seen
  have simple : ((x.lane b).map (Loc.eval t)).Nodup := by
    rw [(c.directions b).source,pad.legal.side_canonical]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  have eq := List.inj_on_of_nodup_map simple (List.mem_of_getElem? src)
    (List.mem_of_getElem? dst) same
  obtain ⟨hi,a⟩ := List.getElem?_eq_some_iff.mp src
  obtain ⟨hk,z'⟩ := List.getElem?_eq_some_iff.mp dst
  have ik := (lane_nodup g b).getElem_inj_iff.mp (a.trans (eq.trans z'.symm))
  have len : i < (path x b).length := by simpa [path_length,nodes] using hi
  have dir := ((g.lanes b).tagged.directed i len d k hit).2
  simp [ik] at dir

end DCH.Unified.Merger.DisjointCoreFront
