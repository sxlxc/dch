module

public import DCH.Hull.ChartSlotPost
public import DCH.Hull.ChartRankPrefix
import Mathlib.Tactic

/-! Postcondition for the rank header update. The complete header
table survives, as do the lists in the first non-full rank and
every higher one. All issued slots remain separate from headers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament
open scoped Classical

variable {h g : ℕ} {t : Mem} {m k : Rows 6}
  {free rest : List (Route h)} {ids : List ℕ} {bs : Buckets (Route h)}
  {r : Route h} {d e : Table h} {old : Word}

structure Ready (e : Table h) (k : Rows 6) (t : Mem) (ids : List ℕ)
    (bs : Buckets (Route h)) (g : ℕ) (r : Route h) (rest : List (Route h)) : Prop where
  pool : Pool e k (t.reg 0) (t.reg 1) rest
  header : Blocks.Table e.addr k ids bs
  separated : Separated e ids
  first : Chain e.addr k (plan g bs).first
  tail : Batch.Lists e.addr k (plan g bs).tail
  known : e.Known r
  names : e.All ((plan g bs).finish r).flatten
  distinct : (((plan g bs).finish r).flatten++rest).Nodup
  unique : (((plan g bs).finish r).flatten.map e.addr).Nodup
  slot : t.reg 5=.ptr (e.addr r)
  number : t.reg 6=.scalar (serial r)
  headers : ids.Nodup

theorem Ranked.survivors (rank : Ranked d m ids bs free) (g : ℕ) :
    Chain d.addr m (plan g bs).first ∧ Batch.Lists d.addr m (plan g bs).tail := by
  have kept : Batch.Lists d.addr m (bs.drop (plan g bs).levels) := fun _ mem =>
    rank.rows _ (List.mem_of_mem_drop mem)
  rcases Blocks.cut_cases bs g with ⟨_,hd,tl⟩|eq
  · rw [hd,tl]
    exact ⟨trivial,fun _ mem => by cases mem⟩
  · rw [eq] at kept
    exact ⟨kept _ (.head _),fun _ mem => kept _ (.tail _ mem)⟩

theorem Result.ready (ok : Result d m old (plan g bs).retired r rest e k t)
    (rank : Ranked d m ids bs free) (separated : Separated d ids)
    (pick : (plan g bs).retired++free=r::rest) :
    Ready e k t ids bs g r rest := by
  let p := plan g bs
  let live := p.first++p.tail.flatten
  have split : bs.flatten=p.retired++live := by
    simpa only [p,live,List.append_assoc] using plan_partition g bs
  have named := rank.names
  have addresses : (bs.flatten.map d.addr).Nodup := by
    have held : bs.flatten.map e.addr=bs.flatten.map d.addr :=
      List.map_congr_left fun z mem => ok.more.held _ (named _ mem)
    rw [←held]
    exact ok.pool.table.nodup (ok.more.all named) (List.nodup_append.mp rank.distinct).1
  rw [split] at named addresses
  rw [List.map_append] at addresses
  have known : d.All live := fun _ mem => named _ (List.mem_append_right _ mem)
  have survivor (xs : List (Route h)) (sub : xs⊆live) (chain : Chain d.addr m xs) :
      Chain e.addr k xs := by
    apply ok.chain (fun _ mem => known _ (sub mem)) chain
    intro i hi hit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (List.nodup_append.mp addresses).2.2 _ hit _
      (List.mem_map.mpr ⟨z,sub hz,rfl⟩) rfl
  have distinct := (allocate_partition g bs free r rest pick).nodup_iff.mpr rank.distinct
  have names : e.All (p.finish r).flatten := by
    rw [flatten_finish]
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact ok.known
    · exact ok.more.known (known _ mem)
  obtain ⟨first_,tails⟩ := rank.survivors g
  exact ⟨ok.pool,rank.headers ok,ok.separated rank.header.live separated,
    survivor _ (fun _ hit => List.mem_append_left _ hit) first_,
    fun b hb => survivor b (fun _ hit => List.mem_append_right _
      (List.mem_flatten.mpr ⟨b,hb,hit⟩)) (tails b hb),ok.known,names,distinct,
    ok.pool.table.nodup names (List.nodup_append.mp distinct).1,ok.output.1,
    ok.output.2.1,rank.unique⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
