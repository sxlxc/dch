module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Expose
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {h p : ℕ} {l r : NTree h} {m : Item} {a f : Rows} {g : Reg}

theorem releaseOpen_exec (nd : (fork p l m r).allAddrs.Nodup)
    (keys : a.keys = (fork p l m r).allAddrs.toFinset)
    (stored : (fork p l m r).NodesStored a p)
    (df : a.Disjoint f) (gp : g rRoot = .ptr p) :
    ∃ b g', releaseRoot.exec ⟨g,a ∪ f⟩ = some ⟨g',b ∪ f⟩ ∧
      b.Disjoint f ∧ Band.Replaces (Band.tree h (fork p l m r)) (Band.triple h l m r) a b ∧ g' rRoot = .ptr l.rootAddr ∧ g' rItem = g rItem ∧
      g' rKey = .ptr r.rootAddr ∧ g' rNull = .nil ∧ b.keys.card ≤ a.keys.card := by
  obtain ⟨⟨row,hp,_,c0,c1,_⟩,hs,hc⟩ := stored
  change a.lookup p = some row at hp
  change row child0Field = .ptr l.rootAddr at c0
  change row child1Field = .ptr r.rootAddr at c1
  have perm := fork_perm p l m r
  obtain ⟨np,n⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨nm,nr,sr⟩ := List.nodup_append.mp n
  obtain ⟨nl,_,sl⟩ := List.nodup_append.mp nm
  have ml : m.addr ∉ l.allAddrs := fun hx => sl _ hx _ (by simp) rfl
  have mr : m.addr ∉ r.allAddrs := fun hx => sr _ (by simp) _ hx rfl
  have lr {x y} (hx : x ∈ l.allAddrs) (hy : y ∈ r.allAddrs) : x ≠ y :=
    sr _ (List.mem_append_left _ hx) _ hy
  have lp {x} (hx : x ∈ l.allAddrs) : x ≠ p := fun e => np (by simp [together,← e,hx])
  have rp {x} (hx : x ∈ r.allAddrs) : x ≠ p := fun e => np (by simp [together,← e,hx])
  have mp : m.addr ≠ p := fun e => np (by simp [together,← e])
  let a0 := a.erase p
  have eq : a0.keys = (together l m r).toFinset := by
    have e : (fork p l m r).allAddrs.toFinset = (p :: together l m r).toFinset := by
      ext i; simp only [List.mem_toFinset]; exact perm.mem_iff
    rw [Finmap.keys_erase,keys,e,List.toFinset_cons,Finset.erase_insert (by simpa using np)]
  have ls : l.NodesStored a0 p := (hc l (by simp [fork])).congr fun _ hx => agreeStruct_erase_ne (lp hx)
  have rs : r.NodesStored a0 p := (hc r (by simp [fork])).congr fun _ hx => agreeStruct_erase_ne (rp hx)
  have ms : ItemStored a0 p m := (hs m (by simp [fork])).congr (agreeStruct_erase_ne mp)
  obtain ⟨rl,hl,_⟩ := l.node_row_stored ls
  obtain ⟨rr,hr,_⟩ := r.node_row_stored rs
  let a1 := a0.insert l.rootAddr (Function.update rl parentField (.ptr l.rootAddr))
  let a2 := a1.insert r.rootAddr (Function.update rr parentField (.ptr r.rootAddr))
  have hr' : a1.lookup r.rootAddr = some rr :=
    (Finmap.lookup_insert_of_ne _ (lr (root_mem l) (root_mem r)).symm).trans hr
  have k1 : a1.keys = a0.keys := keys_insert_of_lookup hl
  have k2 : a2.keys = a0.keys := (keys_insert_of_lookup hr').trans k1
  let g0 := Function.update g rNull Word.nil
  let g1 := Function.update g0 reg5 (.ptr l.rootAddr)
  let g2 := Function.update g1 rKey (.ptr r.rootAddr)
  let g3 := Function.update g2 rRoot (.ptr l.rootAddr)
  have rd0 := Step.exec_read rRoot child0Field reg5 (s := ⟨g0,a ∪ f⟩) gp (lookup_union_owned hp)
  have rd1 := Step.exec_read rRoot child1Field rKey (s := ⟨g1,a ∪ f⟩) gp (lookup_union_owned hp)
  rw [c0] at rd0
  rw [c1] at rd1
  obtain ⟨free,d0⟩ := exec_free_owned (p := rRoot) (reg := g2) gp (Finmap.mem_of_lookup_eq_some hp) df
  have w1 := exec_write_owned (reg := g3) (b := rRoot) (f := parentField) (v := rRoot)
    (by rfl) hl d0
  have w2 := exec_write_owned (reg := g3) (b := rKey) (f := parentField) (v := rKey)
    (by rfl) hr' (disj_of_keys d0 k1)
  have ex : releaseRoot.exec ⟨g,a ∪ f⟩ = some ⟨g3,a2 ∪ f⟩ :=
    Step.exec_seq (Step.exec_clear _ _) (Step.exec_seq rd0 (Step.exec_seq rd1
      (Step.exec_seq free (Step.exec_seq (Step.exec_copy reg5 rRoot ⟨g2,a0 ∪ f⟩) (Step.exec_seq w1 w2)))))
  have keep (i : ℕ) (ne : i ≠ p) : SameLinks a a2 i := by
    let bd : Border := ⟨a,0,fun _ => []⟩
    have ini : bd.links none a0 [i] := by
      intro j hj row hrow
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨row,(Finmap.lookup_erase_ne ne).trans hrow,rfl,rfl⟩
    exact ((ini.parent hl).parent hr') i (by simp)
  have ord : sequenceOf l m r = (fork p l m r).inOrder := by
    simp [sequenceOf,fork,NTree.inOrder,interleave]
  refine ⟨a2,g3,ex,disj_of_keys d0 k2,⟨k2.trans eq,n,⟨⟨⟨?_,?_⟩,⟨p,?_⟩⟩,?_,?_⟩,ord,
    ?_,?_,?_⟩,rfl,rfl,rfl,rfl,by rw [k2]; exact keys_erase_card_le _ _⟩
  · exact (ls.reparent (newPar := l.rootAddr) nl hl).congr fun _ hx =>
      agreeStruct_insert_ne (lr hx (root_mem r))
  · intro i hi; rw [l.levelAt_gt hi]; intro k hk; simp at hk
  · exact ms.congr (agreeStruct_trans
      (agreeStruct_insert_ne (fun e => ml (e.symm ▸ root_mem l)))
      (agreeStruct_insert_ne (fun e => mr (e.symm ▸ root_mem r))))
  · have rs' : r.NodesStored a1 p := rs.congr fun _ hx => agreeStruct_insert_ne (lr (root_mem l) hx).symm
    exact rs'.reparent nr hr'
  · intro i hi; rw [r.levelAt_gt hi]; intro k hk; simp at hk
  · intro i hi
    simp [Band.triple,Band.tree,Band.single,NTree.levelAt,fork,show i ≠ h+1 by omega]
  · intro i hi
    apply keep
    change i ∈ (fork p l m r).inOrder.map Item.addr at hi
    rw [← ord] at hi
    simp only [sequenceOf,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at hi
    rcases hi with (hx|hx)|hx
    · exact lp (List.mem_append_left _ hx)
    · exact hx ▸ mp
    · exact rp (List.mem_append_left _ hx)
  · intro i hi x hx
    apply keep
    change x ∈ (fork p l m r).levelAt i at hx
    exact level_ne nd (by omega : i ≠ h+1) hx (by rw [NTree.levelAt_self]; exact List.mem_singleton_self _)
