module

public import DCH.Unified.Merger.FingerTree24SplitJoin.SliceRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def Batch (back : Bool) (m : Item) (todo : List Item) (w : Wing) (a : Rows) :=
  ∃ c b : Rows, a = c ∪ b ∧ c.Disjoint b ∧ Supply back m todo c ∧ Model w.root w.body w.credit b

def TailBatch (m : Item) (ys : List Item) (r : Wing) (a : Rows) :=
  ∃ b c host, a = b ∪ c ∧ b.Disjoint c ∧ Batch true m ys.reverse r b ∧
    c.keys = {m.addr} ∧ ItemStored c host m

variable {a b c f : Rows} {l r : Wing} {v : NTree 0} {m : Item} {xs ys : List Item}

theorem singletonRows {p : ℕ} (keys : c.keys = [p].toFinset) : ∃ row, c = cell p row := by
  obtain ⟨row,h⟩ := Finmap.mem_iff.mp (show p ∈ c from Finmap.mem_keys.mp (by simp [keys]))
  have he : c.erase p = ∅ := noRows (by simp [Finmap.keys_erase,keys])
  have eq := Finmap.erase_union_singleton _ _ _ h
  rw [he,Finmap.empty_union] at eq
  exact ⟨row,eq.symm⟩

theorem Bottom.pack (bot : Bottom l v r m a) (ord : loose l v r = xs ++ m :: ys)
    (cl : ItemCuts a b f (l.body.map Item.addr) ((loose l v r).map Item.addr) (r.body.map Item.addr)) :
    ∃ row u w, b = cell v.addr row ∪ (u ∪ w) ∧ (cell v.addr row).Disjoint (u ∪ w) ∧
      u.Disjoint w ∧ Batch false m xs l u ∧ TailBatch m ys r w := by
  have perm := bottomPerm ord
  have sl : Slice b b ([v.addr] ++ ((xs.map Item.addr ++ l.addresses) ++
      (ys.reverse.map Item.addr ++ (r.addresses ++ [m.addr])))) :=
    ⟨perm.nodup_iff.mp bot.owned.nd,cl.keys.trans (bot.owned.keys.trans
      (by ext i; simp only [List.mem_toFinset]; exact perm.mem_iff)),fun _ _ => rfl⟩
  obtain ⟨h,s,eq,d,sh,ss⟩ := sl.split
  obtain ⟨row,rfl⟩ := singletonRows sh.keys
  obtain ⟨u,w,rfl,du,su,sw⟩ := ss.split
  obtain ⟨x,p,eu,dx,sx,sp⟩ := su.split
  obtain ⟨y,z,ew,dy,sy,sz⟩ := sw.split
  obtain ⟨q,t,ez,dq,sq,st⟩ := sz.split
  have reg := Band.regular bot.owned.nd
  have same (j i) (hi : i ∈ (forest 0 l v r).level j) : b.lookup i = a.lookup i := by
    refine cl.other _ fun hm => reg.base j ?_ hi
    rw [forest_items,loose_order,List.map_append,List.map_append]; exact hm
  have sort := bot.owned.sorted
  rw [forest_items,loose_order,List.map_append,List.pairwise_append,List.map_append,
    List.pairwise_append] at sort
  have ml := Wing.toModel bot.owned.stored.1.1 bot.left sort.1.1 cl.structural
    (fun j i hi => same j i (by simp [forest,hi])) cl.left sp
  have mr := Wing.toModel bot.owned.stored.2 bot.right sort.2.1 cl.structural
    (fun j i hi => same j i (by simp [forest,hi])) cl.right sq
  have n := reg.items
  rw [forest_items,loose_order,List.map_append,List.map_append] at n
  have nd := (List.nodup_append.mp (List.nodup_append.mp n).1).2.1
  have dl := cl.mid
  rw [ord] at nd dl
  have items : ∀ i ∈ xs ++ m :: ys, ∃ host, ItemStored b host i := by
    intro i hi
    exact (bot.looseStored i (by rw [ord]; exact hi)).imp fun _ hi => hi.congr (cl.structural _)
  obtain ⟨host,ih⟩ := items m (by simp)
  rw [ez,Finmap.disjoint_union_right] at dy
  exact ⟨row,u,w,eq,d,du,⟨x,p,eu,dx,leftSupply sx nd dl items,ml⟩,
    y ∪ q,t,host,by rw [ew,ez,Finmap.union_assoc],
    (Finmap.disjoint_union_left ..).mpr ⟨dy.2,dq⟩,⟨y,q,rfl,dy.1,rightSupply sy nd dl items,mr⟩,
    by simpa using st.keys,ih.congr (agreeStruct_of_lookup_eq (st.lookup _ (by simp)))⟩

variable {w : Wing} {back : Bool}

theorem batchCard (ba : Batch back m xs w a) : a.keys.card ≤ xs.length + 2*w.body.length := by
  obtain ⟨c,b,rfl,d,s,model⟩ := ba
  rw [rows_union_card d,s.keys]
  have := List.toFinset_card_le (xs.map Item.addr)
  rw [List.length_map] at this
  exact Nat.add_le_add this model.card_le

theorem tailCard (ba : TailBatch m ys r a) : a.keys.card ≤ ys.length + 2*r.body.length + 1 := by
  obtain ⟨b,c,_,rfl,d,batch,kc,_⟩ := ba
  have h := batchCard batch
  rw [List.length_reverse] at h
  rw [rows_union_card d,kc,Finset.card_singleton]; omega
