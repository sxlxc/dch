module

public import DCH.Unified.Bootstrap.Functor.CarryCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {p : Point} {t : Mem J S} {out f m : Rows 12}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}
  {a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
    (x.layout.owned ∪ (x.rest ∪ f)) s}
  {pre todo : List (List (Slot j))} {used todoIds : List ℕ}


variable {i last n : ℕ} {w : Word} {bs tail : List ℕ} {m' : Rows 12}

theorem suffix_lift (walk : Suffix m last i w n)
    (path : Arena.SpineAt 2 m ((i :: bs) ++ tail)) (end_ : (i :: bs).getLast (by simp) = last)
    (keep : ∀ a ∈ i :: bs, ∀ row, m.lookup a = some row →
      ∃ r, m'.lookup a = some r ∧ r 0 = row 0 ∧ (row 2 ≠ .nil → r 2 = row 2)) :
    Suffix m' last i w n := by
  induction walk generalizing bs with
  | found rd head =>
    obtain ⟨_, read, eq, _⟩ := keep _ List.mem_cons_self _ rd
    exact .found read (eq.trans head)
  | exhausted rd head =>
    obtain ⟨_, read, eq, _⟩ := keep _ List.mem_cons_self _ rd
    exact .exhausted read (eq.trans head)
  | @skip i r k w n rd nil ne next walk ih =>
    obtain ⟨_, read, eq, back⟩ := keep _ List.mem_cons_self _ rd
    cases bs with
    | nil => exact (ne end_).elim
    | cons a bs =>
      obtain ⟨⟨row, hit, link⟩, spine⟩ := path
      obtain rfl := Option.some.inj (rd.symm.trans hit)
      have same : k = a := Word.ptr.inj (next.symm.trans link)
      subst a
      exact .skip read (eq.trans nil) ne ((back (by rw [next]; simp)).trans next)
        (ih spine end_ (fun x hx => keep x (.tail _ hx)))

theorem CarryState.destination (st : CarryState a site (consumed x.layout.ranks) [] site.ids [] q m)
    (ok : Valid J cp u x amount) (loc : Located u x p dir site) :
    ∃ n, n ≤ rankCapacity j ∧ site.last ≠ scratchAddr J a.v ∧
      Nonempty (Target m site.header site.stop site.last (scratchAddr J a.v)
        (firstSlot (pending x.layout.ranks).flatten) n) := by
  have res := seed_reservation a site
  obtain ⟨ys, split, _, _, n, walk, short⟩ := loc.buckets ok
  have nd := ok.primary.unique
  have path := ok.primary.spine
  simp only [Layout.spine, List.append_assoc, List.nodup_cons, List.nodup_append] at nd path
  have out : ∀ i ∈ x.layout.buckets, i ≠ x.layout.header :=
    fun i hi e => nd.1 (List.mem_append_left _ (e ▸ hi))
  have inBucket : ∀ i ∈ site.stop :: ys, i ∈ x.layout.buckets :=
    fun i hi => split.symm ▸ List.mem_append_right _ hi
  have ctrl : ∀ i ∈ site.stop :: ys, i ∈ controls x.layout :=
    fun i hi => List.mem_toFinset.mpr (.tail _ (inBucket i hi))
  have inc : controls x.layout ⊆ m.keys := by rw [st.keys]; exact Finset.subset_union_right
  have avoid : ∀ i ∈ controls x.layout, i ≠ scratchAddr J a.v := by
    intro i hi e
    apply res.dest
    rw [← Finmap.mem_keys, ok.primary.keys, Layout.spine, ← e]
    simp only [controls, List.mem_toFinset, List.mem_cons] at hi
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    tauto
  have lastEq : (site.stop :: ys).getLast (by simp) = site.last := by
    have ptr := loc.last
    rw [Image.last, split, List.reverse_append, Arena.front, List.head?_append,
      List.head?_reverse, List.getLast?_eq_some_getLast (by simp)] at ptr
    exact Word.ptr.inj ptr
  have lastMem := ctrl site.last (lastEq ▸ List.getLast_mem _)
  have headMem : site.header ∈ controls x.layout := by simp [controls, loc.header]
  have stopMem := ctrl _ List.mem_cons_self
  have sub : ∀ i ∈ x.layout.metadata, i ∈ a.v.heap := by
    intro i hi; rw [a.heap]; exact Finmap.mem_union.mpr (.inl hi)
  obtain ⟨hdr, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (inc headMem))
  obtain ⟨bucket, found⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (inc stopMem))
  have vacancy : scratchAddr J a.v ∈ region x.layout a.v [] := by simp [region, suffixKeys, stationary]
  refine ⟨n, short, avoid _ lastMem, ⟨⟨hdr, bucket, rd, found, Finmap.mem_keys.mp (inc lastMem),
    (st.oldRows ok loc vacancy).1.trans res.blank, by rw [loc.header]; exact (out _ (inBucket _
      List.mem_cons_self)).symm, avoid _ headMem, avoid _ stopMem, ?_⟩⟩⟩
  have spine := path.2
  have unique := nd.2.1
  rw [split, List.append_assoc] at spine
  rw [split] at unique
  apply suffix_lift walk (spine_tail spine) lastEq
  intro i hi row read
  have miss : i ∉ site.ids := fun mem => (List.nodup_append.mp unique).2.2 i mem i hi rfl
  obtain ⟨w, hit, _, kept, back⟩ := loc.keep ok sub i row read
  rw [st.rows i (inc (ctrl i hi)), clearedAt, ite_eq_right miss]
  exact ⟨w, hit, (kept (out i (inBucket i hi))).1, back⟩

end DCH.Unified.Bootstrap.Functor
