module

public import DCH.IntervalTree.PageHomes
import Mathlib.Tactic

/-! A half-full secondary at an internal B-tree node has at most
O(number of blocks · degree · chunk size) physical records, even when
all of its exceptional lines have come from other nodes. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open BTree Snapshot Finset
open scoped Classical

theorem unique_fields {α β : Type*} (rs : List (α × β)) (nd : (rs.map Prod.fst).Nodup)
    {key : α} {a b : β} (ha : (key,a) ∈ rs) (hb : (key,b) ∈ rs) : a = b := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl|ina
    · rcases List.mem_cons.mp hb with eq|inb
      · exact (congrArg Prod.snd eq).symm
      · exact (apart (List.mem_map.mpr ⟨_,inb,rfl⟩)).elim
    · rcases List.mem_cons.mp hb with rfl|inb
      · exact (apart (List.mem_map.mpr ⟨_,ina,rfl⟩)).elim
      · exact ih tail ina inb

theorem localPages_arity {g} (hg : 2 ≤ g) (t : Root ℝ g) (u : NodeName) (ks : Finset ℝ)
    (rec : (u,ks) ∈ localPages hg t) : ks.card < 2*g := by
  cases t with
  | empty | one => contradiction
  | node cs deg =>
    rcases List.mem_cons.mp rec with eq|member
    · have fields := congrArg Prod.snd eq
      change ks = _ at fields
      rw [fields]; exact page_keys_bound hg cs _ deg.2
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp member
      exact (page_owner hg c _ hm).2.2

theorem assigned_volume {g} (hg : 2 ≤ g) (t : Root ℝ g) (ord : t.keys.Pairwise (· < ·))
    (B : Finset Point) (h : ℕ) (pos : 0 < h) (u : NodeName) (internal : 0 < u.1)
    (ks : Finset ℝ) (rec : (u,ks) ∈ localPages hg t) :
    (assigned hg t B h u).length ≤ 2*ks.card := by
  let cs := assigned hg t B h u
  have sub : cs.Sublist (blockChunks B h) := List.filter_sublist
  apply block_chunk_count cs ((blockChunks_valid B h pos).1.sublist sub)
    (fun c hc => ((blockChunks_valid B h pos).2 c (sub.mem hc)).1)
  intro c hc
  have home := beq_iff_eq.mp (List.mem_filter.mp hc).2
  obtain ⟨keys,ek,x,hx,meet⟩ := t.home_page hg c.range u internal home
  have eq := unique_fields _ (t.pages_unique hg ord) ek rec
  exact ⟨x,eq ▸ hx,meet⟩

theorem actual_secondary_capacity {g} (hg : 2 ≤ g) (t : Root ℝ g) (ord : t.keys.Pairwise (· < ·))
    (bs : Finset (Finset Point)) (h : ℕ) (pos : 0 < h) (u : NodeName) (internal : 0 < u.1)
    (S : Finset Point) (actual canonical : Owners NodeName)
    (origin : ∀ p ∈ settled S actual canonical u, ∃ B ∈ bs, ∃ c ∈ assigned hg t B h u, p ∈ c.lines)
    (half : (occupants S actual u).card ≤ 2*(settled S actual canonical u).card)
    (count : ℕ) (history : count ≤ 2*(occupants S actual u).card) :
    count ≤ 8*bs.card*(2*g)*(2*h) := by
  by_cases populated : (settled S actual canonical u).Nonempty
  · obtain ⟨p,hp⟩ := populated
    obtain ⟨B,hB,c,hc,mem⟩ := origin p hp
    have home := beq_iff_eq.mp (List.mem_filter.mp hc).2
    obtain ⟨keys,rec,_⟩ := t.home_page hg c.range u internal home
    have sk := localPages_arity hg t u keys rec
    suffices cap : count ≤ 8*bs.card*keys.card*(2*h) from
      cap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sk.le))
    apply secondary_size bs (fun B => assigned hg t B h u) keys (2*h) S actual canonical u
      (fun B _ => (blockChunks_valid B h pos).1.filter _) _ _ _ origin half count history
    · intro B _ c mc
      exact ((blockChunks_valid B h pos).2 c (List.mem_filter.mp mc).1).1
    · intro B _ c mc
      have selected := beq_iff_eq.mp (List.mem_filter.mp mc).2
      obtain ⟨ks,record,x,hx,hit⟩ := t.home_page hg c.range u internal selected
      exact ⟨x,unique_fields _ (t.pages_unique hg ord) record rec ▸ hx,hit⟩
    · intro B _ c mc
      exact ((blockChunks_valid B h pos).2 c (List.mem_filter.mp mc).1).2.1.le
  · have zero := Finset.not_nonempty_iff_eq_empty.mp populated
    rw [zero,Finset.card_empty,mul_zero] at half
    omega

end DCH.IntervalTree
