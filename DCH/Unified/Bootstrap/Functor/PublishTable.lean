module

public import DCH.Unified.Bootstrap.Functor.BucketWrite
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



theorem Valid.bucket_mem (ok : Valid J cp u x amount) {i} (hi : i ∈ x.layout.buckets) :
    i ∈ x.layout.metadata := by
  rw [← Finmap.mem_keys, ok.primary.keys]
  simp [Layout.spine, hi]

theorem FinalCarry.levels (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs) :
    Levels (publishedRows m part v) 0 (published x.layout v) x.layout.buckets := by
  obtain ⟨ys, split, levels, len, _⟩ := loc.buckets ok
  obtain ⟨stop, _, _, _, skip, nd, _⟩ := loc.control ok
  have addr : v.addr = scratchAddr J a.v := ins.address
  rw [split] at nd
  obtain ⟨_, tail, separate⟩ := List.nodup_append.mp nd
  obtain ⟨r, rd, head, _⟩ := levels.1
  obtain ⟨w, z, read, post, w0, _, z0, z1, _⟩ := final.bucket ok loc v stop rd
  have old : part.target.residual.lookup site.stop = some w := by
    rw [final.residual, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read), read]
  have hit := old.symm.trans part.target.target.found
  have peer : part.target.target.bucket 0 = firstSlot ((pending x.layout.ranks).head?.getD []) := by
    rw [← Option.some.inj hit, w0, ite_eq_right skip, head]
  rw [published, ← loc.count, split]
  refine Levels.insert levels (final.kept ok loc v) ?_ ?_ ?_ ?_
  · intro i hi
    have mem : i ∈ x.layout.buckets := split.symm ▸ List.mem_append_left (site.stop :: ys) hi
    obtain ⟨r, rd⟩ := Finmap.mem_iff.mp (ok.bucket_mem mem)
    obtain ⟨_, _, _, post, b0, b1, a0, a1, _⟩ := final.bucket ok loc v mem rd
    have ne := separate i hi site.stop List.mem_cons_self
    exact ⟨_, post, by rw [a0, ite_eq_right ne, b0, ite_eq_left hi],
      by rw [a1, ite_eq_right ne, b1, ite_eq_left hi]⟩
  · intro i hi r rd
    have mem : i ∈ x.layout.buckets := split.symm ▸ List.mem_append_right _ (.tail _ hi)
    obtain ⟨_, _, _, post, b0, b1, a0, a1, _⟩ := final.bucket ok loc v mem rd
    have ne : i ≠ site.stop := fun e => (List.nodup_cons.mp tail).1 (e ▸ hi)
    have miss : i ∉ site.ids := fun h => separate i h i (.tail _ hi) rfl
    exact ⟨_, post, by rw [a0, ite_eq_right ne, b0, ite_eq_right miss],
      by rw [a1, ite_eq_right ne, b1, ite_eq_right miss]⟩
  · exact ⟨_, post, by rw [z0, ite_eq_left rfl, addr], by rw [z1, ite_eq_left rfl, len]⟩
  · exact ⟨_, by rw [addr]; exact final.entry v, rfl, peer, peer⟩

end DCH.Unified.Bootstrap.Functor
