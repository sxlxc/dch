module
public import DCH.Unified.Merger.DisjointCoreWindow.LinkCaps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane

variable {h g : Heap} {xs ys l r patch pre post : List Loc} {a b p v : Loc}
  {w : Word} {j : PointerBridgeSearch.Links}

def Existing (h g : Heap) (a b : Loc) (patch xs : List Loc) :=
  ∀ v ∈ xs, ∀ l r u w, h.lookup v.node = some (searchRow v l r u w) →
    g.lookup v.node = some (searchRow v
      (if v.node = b.node then before (a::patch) else l)
      (if v.node = a.node then after (patch ++ [b]) else r) u w)

theorem pointsTo.extend (m : pointsTo xs w) (sub : xs ⊆ ys) : pointsTo ys w :=
  m.imp_right (fun ⟨u,mu,eq⟩ => ⟨u,sub mu,eq⟩)

theorem pointsTo.replace (m : pointsTo (xs ++ p::ys) w) (ne : w ≠ .ptr p.node)
    (patch : List Loc) : pointsTo (xs ++ patch ++ ys) w := by
  rcases m with rfl|⟨u,mu,rfl⟩
  · exact .inl rfl
  refine .inr ⟨u,?_,rfl⟩
  simp only [List.mem_append,List.mem_cons] at mu ⊢
  exact mu.elim (fun e => .inl (.inl e)) (fun e =>
    .inr (e.resolve_left (fun eq => ne (by rw [eq]))))

theorem last_test (nd : ((l ++ v::r).map Loc.node).Nodup)
    (eq : pre ++ [a] = l ++ v::r) :
    (if v.node = a.node then after (patch ++ [b]) else after (r ++ p :: b :: post)) =
      after (r ++ (patch ++ b :: post)) := by
  have last : before (l ++ v::r) = .ptr a.node := by
    rw [← eq,before,List.getLast?_concat];rfl
  let e : Endpoints := ⟨0,0,0,a.node⟩
  have adj := before_join (e:=e) nd last (patch ++ b :: post)
  have same : after (patch ++ b :: post) = after (patch ++ [b]) := by cases patch <;> rfl
  rw [← adj,same]
  change _ = if v.node = a.node then _ else _
  split
  · rfl
  next ne =>
    cases r with
    | nil => exact (ne (by simpa [before,optPtr] using last)).elim
    | cons => rfl

theorem first_test (nd : ((l ++ v::r).map Loc.node).Nodup)
    (eq : b::post = l ++ v::r) :
    (if v.node = b.node then before (a::patch) else before ((pre ++ [a]) ++ p :: l)) =
      before (((pre ++ [a]) ++ patch) ++ l) := by
  have first : after (l ++ v::r) = .ptr b.node := by rw [← eq];rfl
  let e : Endpoints := ⟨0,0,b.node,0⟩
  have adj := after_join (e:=e) nd first ((pre ++ [a]) ++ patch)
  have same : before ((pre ++ [a]) ++ patch) = before (a::patch) := by
    rw [List.append_assoc,List.singleton_append,before,List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  rw [← adj,same]
  change _ = if v.node = b.node then _ else _
  split
  · rfl
  next ne =>
    cases l with
    | nil => exact (ne (Word.ptr.inj first)).elim
    | cons =>
      rw [← List.singleton_append (x:=p),← List.append_assoc,before,
        List.getLast?_append_of_ne_nil _ (by simp)];rfl

theorem distinct_sides (nd : ((xs ++ ys).map Loc.node).Nodup) (mv : v ∈ xs) (ma : a ∈ ys) :
    v.node ≠ a.node := by
  rw [List.map_append] at nd
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem mv) _ (List.mem_map_of_mem ma)

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
