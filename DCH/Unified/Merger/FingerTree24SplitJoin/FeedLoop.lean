module

public import DCH.Unified.Merger.FingerTree24SplitJoin.FeedOne
public import DCH.Unified.Merger.FingerTree24SplitJoin.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def feedLoop (back : Bool) := repeatWhileNeq srcItem stopReg gReg (feedOne back)

structure Supply (back : Bool) (m : Item) (xs : List Item) (a : Rows) : Prop where
  keys : a.keys = (xs.map Item.addr).toFinset
  nd : ((xs ++ [m]).map Item.addr).Nodup
  links : ∀ u x v, xs = u ++ x :: v → ∃ host row, ItemStored a host x ∧
    a.lookup x.addr = some row ∧ row (inward back) = endWord false (v ++ [m])

variable {s : Mem} {a b f : Rows} {m : Item} {back : Bool} {q : ℕ}

theorem feedLoop_runs (done todo : List Item)
    (hh : s.heap = a ∪ (b ∪ f)) (da : a.Disjoint (b ∪ f)) (db : b.Disjoint f)
    (src : Supply back m todo a) (acc : Model (s.reg accRoot) (view back done) q b)
    (ep : s.reg accItem = endWord (!back) (view back done))
    (cur : s.reg srcItem = endWord false (todo ++ [m])) (stop : s.reg stopReg = .ptr m.addr)
    (sort : List.Pairwise (· < ·) ((view back (done ++ todo)).map Item.key)) :
    ∃ t z q' k, (feedLoop back).Runs s t k (f.keys.card + 2*(done.length+todo.length) + 1) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Model (t.reg accRoot) (view back (done ++ todo)) q' z ∧
      t.reg srcRoot = s.reg srcRoot ∧ t.reg srcItem = .ptr m.addr ∧
      t.reg accItem = endWord (!back) (view back (done ++ todo)) ∧ t.reg stopReg = .ptr m.addr ∧
      k + C_pot_join * q' ≤ C_pot_join * q + feedCost * todo.length + 1 := by
  induction todo generalizing s a b q done with
  | nil =>
    have em : a = ∅ := noRows (by simpa using src.keys)
    rw [em,Finmap.empty_union] at hh
    have gm : s.reg srcItem = .ptr m.addr := cur
    have run : (feedLoop back).Runs s s 1 s.size := whileNeq_done (gm.trans stop.symm)
    rw [List.append_nil]
    refine ⟨s,b,q,1,run.mono le_rfl ?_,hh,db,acc,rfl,gm,ep,stop,by simp; omega⟩
    have := acc.card_le
    rw [view_length] at this
    rw [Store.size,hh,rows_union_card db]; simp; omega
  | cons x todo ih =>
    have gm : s.reg srcItem = .ptr x.addr := cur
    have nd := src.nd
    rw [List.cons_append,List.map_cons,List.nodup_cons] at nd
    have go : s.reg srcItem ≠ s.reg stopReg := by
      rw [gm,stop]; exact fun e => nd.1 (by simp [Word.ptr.inj e])
    have nt : ([x.addr] ++ todo.map Item.addr).Nodup := by
      simpa using (List.nodup_append.mp (by rw [← List.map_append]; exact src.nd :
        ((x :: todo).map Item.addr ++ [m].map Item.addr).Nodup)).1
    obtain ⟨c,d,eq,cd,kc,kd⟩ := partition_rows nt src.keys
    have ds := da
    rw [eq,Finmap.disjoint_union_left] at ds
    have dd := ds.2
    rw [Finmap.disjoint_union_right] at dd
    have dh : d ∪ (b ∪ f) = b ∪ (d ∪ f) := by
      rw [← Finmap.union_assoc,Finmap.union_comm_of_disjoint dd.1,Finmap.union_assoc]
    have dc : c.Disjoint (b ∪ (d ∪ f)) := by
      rw [← dh]; exact (Finmap.disjoint_union_right ..).mpr ⟨cd,ds.1⟩
    have bd := (Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ dd.1,db⟩
    have nx : c.lookup x.addr = a.lookup x.addr := restrict_rows eq kc (by simp)
    obtain ⟨host,row,ic,hl,link⟩ := src.links [] x todo rfl
    have lt : ∀ y ∈ view back done, if back then x.key < y.key else y.key < x.key := by
      cases back
      · simp only [view, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons] at sort ⊢
        exact fun y hy => (List.pairwise_append.mp sort).2.2 _ (List.mem_map_of_mem hy)
          _ (List.mem_cons_self ..)
      · simp only [view, ↓reduceIte, List.reverse_append, List.reverse_cons,
          List.map_append, List.map_singleton] at sort ⊢
        exact fun y hy => (List.pairwise_append.mp sort).2.2 _ (by simp) _ (List.mem_map_of_mem hy)
    rw [eq,Finmap.union_assoc,dh] at hh
    obtain ⟨u,z,p,j,body,hu,dz,model,root,it,ai,st,cost⟩ :=
      feedOne_runs hh dc bd (by simpa using kc) (ic.congr (agreeStruct_of_lookup_eq nx))
        (nx.trans hl) gm acc ep lt
    have rest : Supply back m todo d := by
      refine ⟨kd,nd.2,?_⟩
      intro pre y suf hy
      obtain ⟨h,r,i,l,n⟩ := src.links (x :: pre) y suf (by simp [hy])
      have e := restrict_rows (eq.trans (Finmap.union_comm_of_disjoint cd)) kd
        (List.mem_map_of_mem (show y ∈ todo by simp [hy]) (f := Item.addr))
      exact ⟨h,r,i.congr (agreeStruct_of_lookup_eq e),e.trans l,n⟩
    rw [← view_snoc] at model ai
    have dz' := (Finmap.disjoint_union_right ..).mp dz
    rw [← Finmap.union_assoc,Finmap.union_comm_of_disjoint dz'.1,Finmap.union_assoc] at hu
    have join : done ++ [x] ++ todo = done ++ x :: todo := by simp
    obtain ⟨t,w,q',k,tail,ht,dw,mt,rt,gi,ga,gs,work⟩ := ih (done ++ [x]) hu
      ((Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ dz'.1,dd.2⟩)
      dz'.2 rest model ai (it.trans link) (st.trans stop) (by rwa [join])
    rw [join] at mt ga
    have full := whileNeq_step go body tail
    refine ⟨t,w,q',_,full.mono le_rfl ?_,ht,dw,mt,rt.trans root,gi,ga,gs,?_⟩
    · have card : d.keys.card ≤ todo.length := by
        rw [kd]; simpa using List.toFinset_card_le (todo.map Item.addr)
      have := body.input_size; have := body.output_size
      simp only [rows_union_card dd.2,view_length,List.length_append,List.length_cons,List.length_nil] at *; omega
    · rw [List.length_cons,Nat.mul_succ]; omega
