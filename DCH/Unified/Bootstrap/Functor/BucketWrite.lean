module

public import DCH.Unified.Bootstrap.Functor.LevelWrite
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

variable {e : u.data.frame.Addition p} {v : Slot j} {y : AddStore J}
  {part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a}



theorem FinalCarry.bucket (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (v : Slot j) {i r} (hi : i ∈ x.layout.buckets)
    (rd : x.layout.metadata.lookup i = some r) :
    ∃ w z, m.lookup i = some w ∧ (publishedRows m part v).lookup i = some z ∧
      w 0 = (if i ∈ site.ids then .nil else r 0) ∧
      w 1 = (if i ∈ site.ids then .scalar 0 else r 1) ∧
      z 0 = (if i = site.stop then .ptr (scratchAddr J a.v) else w 0) ∧
      z 1 = (if i = site.stop then .scalar site.size else w 1) ∧
      (r 2 ≠ .nil → z 2 = if i = site.last then .ptr (scratchAddr J a.v) else r 2) ∧
      (i = site.last → z 2 = .ptr (scratchAddr J a.v)) ∧
      BlankFrom (publishedRows m part v) 3 i := by
  have res := seed_reservation a site
  have ne : i ≠ site.header := fun e => (loc.control ok).2.2.1 (e ▸ hi)
  have nd : i ≠ scratchAddr J a.v := fun e => res.dest (e ▸ Finmap.mem_of_lookup_eq_some rd)
  have sub : ∀ i ∈ x.layout.metadata, i ∈ a.v.heap := by
    intro k hk; rw [a.heap]; exact Finmap.mem_union.mpr (.inl hk)
  obtain ⟨row, read, _, stable, back⟩ := loc.keep ok sub i r rd
  obtain ⟨h0, h1⟩ := stable (loc.header ▸ ne)
  change (bookRows a.v site).lookup i = some row at read
  have other : ∀ k : Fin 12, k ≠ 2 → row k = r k := by
    intro k nk
    rcases res.other i ne _ rd with eq | eq <;> rw [Option.some.inj (read.symm.trans eq)]
    · exact Function.update_of_ne nk ..
  let w := if i ∈ site.ids then clearBucket row else row
  have mid : m.lookup i = some w := by
    rw [final.read_control (by exact List.mem_toFinset.mpr (.tail _ hi)), clearedAt, read]
    unfold w; split <;> rfl
  have post : (publishedRows m part v).lookup i =
      some (bucketWrite i site.stop site.last (scratchAddr J a.v) (.scalar site.size) w) :=
    write_bucket ne nd mid
  have kept : ∀ k : Fin 12, 2 ≤ k.val → w k = row k := by
    intro k hk
    unfold w clearBucket
    split
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rfl
  refine ⟨_, _, mid, post, ?_, ?_, (bucketWrite_fields i).1, (bucketWrite_fields i).2.1, ?_, ?_, ?_⟩
  · unfold w; split <;> first | rfl | exact h0
  · unfold w; split <;> first | rfl | exact h1
  · intro h; rw [bucketWrite_two, kept 2 (by decide), back h]
  · intro h; rw [bucketWrite_two, ite_eq_left h]
  · intro z rz k hk
    obtain rfl := Option.some.inj (rz.symm.trans post)
    have lo : 2 < (Fin.castAdd 2 k).val := hk
    rw [(bucketWrite_fields i).2.2 k hk, kept _ lo.le, other _ (by omega)]
    exact ok.tidy.buckets i hi _ rd k hk

theorem FinalCarry.kept (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (v : Slot j) :
    LinksKept x.layout.metadata (publishedRows m part v) (pending x.layout.ranks).flatten := by
  intro w hw r rd
  have sub : w.addr ∈ region x.layout a.v [] := by
    apply Finset.mem_union_left
    rw [ids_eq]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
  have ne : w.addr ≠ site.header := fun e => (final.state.oldRows ok loc sub).2
    (by simp [controls, e, loc.header])
  have res := seed_reservation a site
  rw [final.tail ok loc sub (fun e => res.dest (e ▸ Finmap.mem_of_lookup_eq_some rd))]
  rcases res.other _ ne _ rd with eq | eq
  · exact ⟨_, eq, fun _ _ => rfl⟩
  · exact ⟨_, eq, fun _ nk => Function.update_of_ne nk ..⟩

end DCH.Unified.Bootstrap.Functor
