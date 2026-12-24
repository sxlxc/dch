module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutSurvivors
import Mathlib.Tactic

/-! A contiguous sublist of either surviving cut deck is a legal
retirement interval. The complementary heap retains both exterior fingers,
the successor's back-link, and the incoming link read from the root or
the preceding cut. The interval may be empty. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}


open DisjointCoreBack DisjointCoreCreate RenewPrep
variable {left right : List Cut}

def hook (root : ℕ) (left right : List Cut) : Slab.Hook :=
  ⟨root,(left.map Cut.addr).getLast?,(right.map Cut.addr).head?⟩

theorem start_eq (cs right : List Cut) :
    cutStart cs (right.map Cut.addr).head? = front ((cs ++ right).map Cut.addr) := by
  cases cs <;> rfl

theorem Shadow.read (a : Shadow root d (left ++ c :: right) h) :
    ∃ row, h.lookup c.addr = some row ∧ clear row =
      cutRow c (optPtr (left.map Cut.addr).getLast?) (front (right.map Cut.addr)) := by
  obtain ⟨_,deck,_,same⟩ := a
  obtain ⟨_,lk,fields⟩ := same c (by simp) _ (deck.read rfl)
  refine ⟨_,lk,?_⟩
  funext j
  fin_cases j <;> first | rfl | exact fields _ (by unfold body;decide)

theorem Shadow.slice (a : Shadow root d (left ++ cs ++ right) h) :
    Slice h (right.map Cut.addr).head? (left.map Cut.addr).getLast? cs := by
  induction cs generalizing left with
  | nil => trivial
  | cons c cs ih =>
    have b : Shadow root d (left ++ c :: (cs ++ right)) h := by
      simpa only [List.append_assoc,List.cons_append] using a
    obtain ⟨_,lk,fields⟩ := b.read
    refine ⟨⟨_,lk,by rw [start_eq,fields]⟩,?_,?_⟩
    · have nd := (List.nodup_cons.mp b.choose_spec.1.unique).2
      rw [List.map_append,List.map_cons,List.map_append] at nd
      have off := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      intro e
      have eq : (right.map Cut.addr).head? = some c.addr := by
        cases hr : (right.map Cut.addr).head? with
        | none => rw [hr] at e; contradiction
        | some i => rw [hr] at e; exact congrArg some (Word.ptr.inj e).symm
      exact off (List.mem_append_right _ (List.mem_of_head? eq))
    have next_ := ih (left:=left++[c]) (by simpa only [List.append_assoc,List.singleton_append] using a)
    simpa using next_

theorem Shadow.head (a : Shadow root d cs h) :
    ∃ r, h.lookup root = some r ∧ r (cutHeadField d) = front (cs.map Cut.addr) := by
  obtain ⟨_,deck,top,_⟩ := a
  obtain ⟨_,rd,eq⟩ := deck.header
  obtain ⟨_,lk,fields⟩ := top _ rd
  exact ⟨_,lk,(fields _ (by cases d <;> unfold heads <;> decide)).trans eq⟩

theorem Shadow.fences (a : Shadow root d (left ++ cs ++ right) h) :
    Fences (cutHeadField d) h (hook root left right) cs := by
  obtain ⟨_,top,first⟩ := a.head
  refine ⟨?_,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some top),?_,?_⟩
  · cases left using List.reverseRecOn with
    | nil =>
      change ∃ r, h.lookup root = some r ∧ r (cutHeadField d) = cutStart cs (right.map Cut.addr).head?
      exact ⟨_,top,first.trans (start_eq ..).symm⟩
    | append_singleton l z =>
      have shadow : Shadow root d (l ++ z :: (cs++right)) h := by simp [List.append_assoc] at a;exact a
      obtain ⟨_,lk,eq⟩ := shadow.read
      have link : ∃ r, h.lookup z.addr = some r ∧ r 2 = cutStart cs (right.map Cut.addr).head? :=
        ⟨_,lk,(show _ = front ((cs++right).map Cut.addr) from congrFun eq 2).trans (start_eq ..).symm⟩
      simpa [RenewPrep.cutEntry,hook] using link
  · intro i hit
    cases right with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨_,lk,_⟩ := a.read
      cases Option.some.inj hit
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rintro rfl i hit
  cases right with
  | nil => contradiction
  | cons z zs =>
    rw [List.append_nil] at a
    obtain ⟨_,lk,eq⟩ := a.read
    cases Option.some.inj hit
    exact ⟨_,lk,congrFun eq 7⟩

def retained (h : Heap) (cs : List Cut) := Arena.clearedRows h (cs.flatMap Cut.ids)

theorem Shadow.cutout (a : Shadow root d (left ++ cs ++ right) h)
    (points : Cuts.Definitions h cs) :
    ∃ g, Split h g (retained h cs) ∧ Inventory g (cs.flatMap Cut.ids) ∧
      Slice g (right.map Cut.addr).head? (left.map Cut.addr).getLast? cs ∧
      Cuts.Definitions g cs ∧ Fences (cutHeadField d) (retained h cs) (hook root left right) cs := by
  let ids := cs.flatMap Cut.ids
  obtain ⟨_,deck,_,fields⟩ := id a
  have live : ids.toFinset ⊆ h.keys := by
    intro i m
    obtain ⟨c,mc,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp m)
    have member : c ∈ left ++ cs ++ right := by simp [mc]
    obtain ⟨_,_,lk⟩ := deck.payload _ member
    obtain ⟨_,rd,_⟩ := fields c member _ lk
    simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at hit
    rw [Finmap.mem_keys]
    rcases hit with rfl | rfl | rfl
    · exact Finmap.mem_of_lookup_eq_some rd
    · exact Finmap.mem_of_lookup_eq_some (points c mc).1
    exact Finmap.mem_of_lookup_eq_some (points c mc).2
  have head := deck.distinct
  simp only [List.flatMap_append,List.nodup_cons,List.nodup_append] at head
  have nd : ids.Nodup := head.2.1.2.1
  let g := Arena.clearedRows h (h.keys \ ids.toFinset).toList
  have key : g.keys = ids.toFinset := by
    ext i
    simp only [g,Arena.clearedRows_keys,Finset.toList_toFinset,Finset.mem_sdiff]
    exact ⟨fun hi => by tauto,fun hi => ⟨live hi,fun p => p.2 hi⟩⟩
  have part : Split h g (retained h cs) := by
    have sub : SymbolicCreate.HeapSub g h := by
      intro i r lk
      rw [show g = _ from rfl,Arena.clearedRows_lookup] at lk
      split at lk
      · contradiction
      exact lk
    have sp := BackChain.split_of_sub sub
    rw [key] at sp
    have eq : Arena.clearedRows h ids.toFinset.toList = retained h cs := by
      apply Finmap.ext_lookup
      intro i
      simp [retained,Arena.clearedRows_lookup,ids]
    rwa [eq] at sp
  have inside (i) (m : i ∈ ids) : g.lookup i = h.lookup i := by
    rw [part.eq,Finmap.lookup_union_left]
    rwa [←Finmap.mem_keys,key,List.mem_toFinset]
  have outside (i) (m : i ∉ ids) : (retained h cs).lookup i = h.lookup i :=
    (Arena.clearedRows_lookup ..).trans (ite_eq_right m)
  have middle (z) (m : z ∈ cs) (i) (n : i ∈ z.ids) := inside i (List.mem_flatMap.mpr ⟨_,m,n⟩)
  refine ⟨_,part,Inventory.from_keys key nd,a.slice.move
    (fun i m => inside _ ((Cut.addr_sub _).subset m)),?_,?_⟩
  · exact fun c m => ⟨(middle c m _ (by simp [Cut.ids])).trans (points c m).1,
      (middle c m _ (by simp [Cut.ids])).trans (points c m).2⟩
  have top : root ∉ ids := fun m => head.1 (List.mem_append_left _ (List.mem_append_right _ m))
  have prev_ : ∀ i, (left.map Cut.addr).getLast? = some i → i ∉ ids :=
    fun _ e m => head.2.1.2.2 _ ((Cut.addr_sub _).subset (List.mem_of_getLast? e)) _ m rfl
  have next_ : ∀ i, (right.map Cut.addr).head? = some i → i ∉ ids :=
    fun _ e m => head.2.2.2 _ (List.mem_append_right _ m) _
      ((Cut.addr_sub _).subset (List.mem_of_head? e)) rfl
  have fence := a.fences
  have keep {i : ℕ} (off : i ∉ ids) (m : i ∈ h.keys) : i ∈ (retained h cs).keys := by
    rw [retained,Arena.clearedRows_keys]
    exact Finset.mem_sdiff.mpr ⟨m,fun n => off (List.mem_toFinset.mp n)⟩
  refine ⟨?_,keep top fence.root,fun i e => keep (next_ i e) (fence.post i e),?_⟩
  · have entry := fence.entry
    unfold RenewPrep.cutEntry at entry ⊢
    cases e : (hook root left right).pre with
    | none => rw [e] at entry;simpa only [hook,outside root top] using entry
    | some i => rw [e] at entry;simpa only [outside i (prev_ i e)] using entry
  intro emp i e
  obtain ⟨_,lk,eq⟩ := fence.back emp i e
  exact ⟨_,(outside i (next_ i e)).trans lk,eq⟩

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
