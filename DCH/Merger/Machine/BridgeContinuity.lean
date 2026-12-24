module

public import DCH.Merger.Machine.BridgeGuards
public import DCH.Merger.Machine.BridgeTransaction

/-! Public-chain continuity after replacing an old live handle by its
fresh reported interval. Instantiation with an empty old list initializes
the two neighbor fields on a creation packet. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

theorem away_front (pre fresh post : List ℕ) (distinct : (pre++fresh++post).Nodup) :
    (pre.dropLast++post).Disjoint (pre.getLast?.toList++fresh) := by
  cases pre using List.reverseRecOn with
  | nil =>
    simpa only [List.dropLast_nil,List.nil_append,List.getLast?_nil,Option.toList_none] using
      (List.nodup_append'.mp (by simpa using distinct : (fresh++post).Nodup)).2.2.symm
  | append_singleton head_ q =>
    have nd : (head_++q::(fresh++post)).Nodup := by simpa [List.append_assoc] using distinct
    obtain ⟨_,tail,D⟩ := List.nodup_append'.mp nd
    have ⟨out,ts⟩ := List.nodup_cons.mp tail
    have separate := (List.nodup_append'.mp ts).2.2
    simp only [List.dropLast_concat,List.getLast?_concat,Option.toList_some,List.singleton_append]
    intro a ha hb
    rcases List.mem_append.mp ha with left|right
    · exact D left (by rcases List.mem_cons.mp hb with rfl|ok <;> simp_all)
    · rcases List.mem_cons.mp hb with rfl|ok
      · exact out (List.mem_append_right _ right)
      · exact separate ok right

theorem stitch_doubly_preserved {was h : Storage} {pre old fresh post : List ℕ} (prior : Doubly was (pre++old++post))
    (saved : ∀ a∈pre++post,∀ f : Fin 9,f=1 ∨ f=6 → read h a f=read was a f)
    (distinct : (pre++fresh++post).Nodup) (live : ∀ a∈pre++fresh++post,a∈h.keys) :
    let k := applyEdits h (stitch pre.getLast? post.head? fresh)
    Doubly k (pre++fresh++post) ∧ ∀ a∈fresh,read k a 2=some (.ptr a) := by
  let l := pre.getLast?
  let r := post.head?
  have sub : (l.toList++fresh++r.toList).Sublist (pre++fresh++post) := by
    have lo : l.toList.Sublist pre := by cases eq : l with
      | none => simp
      | some a => simpa using List.mem_of_getLast? (show pre.getLast?=some a from eq)
    have hi : r.toList.Sublist post := by cases eq : r with
      | none => simp
      | some a => simpa using List.mem_of_head? (show post.head?=some a from eq)
    exact (lo.append (List.Sublist.refl _)).append hi
  obtain ⟨fw,bw,visible⟩ := stitch_boundary h l r fresh (distinct.sublist sub) (fun a ha => live a (sub.subset ha))
  have away := away_front pre fresh post distinct
  have rev : (post.reverse++fresh.reverse++pre.reverse).Nodup := by simpa [List.append_assoc] using (List.nodup_reverse.mpr distinct)
  have back := away_front post.reverse fresh.reverse pre.reverse rev
  let k := applyEdits h (stitch l r fresh)
  refine ⟨⟨splice_links 6 pre old fresh post .nil prior.forward fw (fun a ha => ?_),?_⟩,visible⟩
  · apply (stitch_frame h l r fresh a 6 (by intro e;contradiction) (fun _ => away ha) (by intro e;contradiction)).trans
    exact saved a ((List.Sublist.append (List.dropLast_sublist pre) (List.Sublist.refl post)).subset ha) 6 (.inr rfl)
  · have before : Links was 1 (post.reverse++old.reverse++pre.reverse) .nil := by simpa [List.append_assoc] using prior.backward
    have core : Links k 1 (post.reverse.getLast?.toList++fresh.reverse) (nextAt pre.reverse .nil) := by
      simpa [k,l,r,name,nextAt] using bw
    have fixed := splice_links 1 post.reverse old.reverse fresh.reverse pre.reverse .nil before core (fun a ha =>
      (stitch_frame h l r fresh a 1 (fun _ hit => back ha (by simpa [r,List.mem_append,or_comm] using hit))
        (by intro e;contradiction) (by intro e;contradiction)).trans (saved a (by
        have inside := (List.Sublist.append (List.dropLast_sublist post.reverse) (List.Sublist.refl pre.reverse)).subset ha
        simpa [List.mem_append,or_comm] using inside) 1 (.inl rfl)))
    simpa [List.append_assoc] using fixed

theorem stitch_doubly {h : Storage} {pre old fresh post : List ℕ} (prior : Doubly h (pre++old++post))
    (distinct : (pre++fresh++post).Nodup) (live : ∀ a∈pre++fresh++post,a∈h.keys) :
    let k := applyEdits h (stitch pre.getLast? post.head? fresh)
    Doubly k (pre++fresh++post) ∧ ∀ a∈fresh,read k a 2=some (.ptr a) :=
  stitch_doubly_preserved prior (fun _ _ _ _ => rfl) distinct live

theorem stitch_initial (h : Storage) (xs : List ℕ) (unique : xs.Nodup) (live : ∀ a∈xs,a∈h.keys) :
    let k := applyEdits h (stitch none none xs)
    Doubly k xs ∧ ∀ a∈xs,read k a 2=some (.ptr a) := by
  simpa only [List.nil_append,List.append_nil,List.getLast?_nil,List.head?_nil] using
    (stitch_doubly (pre:=[]) (old:=[]) (post:=[]) (fresh:=xs) (h:=h) ⟨trivial,trivial⟩ (by simpa using unique) (by simpa using live))

/-- The old doubly linked list really supplies both stopping guards
given only the public locator of the deleted point. -/
theorem Doubly.guards {h : Storage} {pre post : List ℕ} {p} (d : Doubly h (pre++p::post)) :
    read h p 1=some (name pre.getLast?) ∧ read h p 6=some (name post.head?) := by
  have f := ((links_append pre (p::post) .nil).mp d.forward).2.1
  have rev : Links h 1 (post.reverse++p::pre.reverse) .nil := by simpa [List.append_assoc] using d.backward
  have b := ((links_append post.reverse (p::pre.reverse) .nil).mp rev).2.1
  simpa [nextAt,name] using And.intro b f

end DCH.Merger.Physical.BridgeCode
