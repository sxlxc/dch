module

public import DCH.Unified.Merger.FingerTree24SplitJoin.PairFinish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- Drop a binary root and make both children self-parenting. The separator
remains live, with its old host field, until the bottom commit. -/
def releaseRoot : Step R 10 := Step.seqList [
  .clear rNull, .read rRoot child0Field reg5, .read rRoot child1Field rKey,
  .free rRoot, .copy reg5 rRoot, .write rRoot parentField rRoot, .write rKey parentField rKey]

def fork {h : ℕ} (p : ℕ) (l : NTree h) (m : Item) (r : NTree h) : NTree (h+1) :=
  ⟨p,[m],[l,r],by simp,by simp,rfl⟩

variable {h p : ℕ} {l r : NTree h} {m : Item} {a f : Rows} {g : Reg}

theorem fork_perm (p : ℕ) (l : NTree h) (m : Item) (r : NTree h) :
    (fork p l m r).allAddrs.Perm (p :: together l m r) := by
  refine (NTree.allAddrs_branch_perm _).trans ?_
  simp only [fork,together,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil, List.cons_append,List.nil_append]
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append,List.count_cons,List.count_nil]
  omega

theorem releaseRoot_exec (nd : (fork p l m r).allAddrs.Nodup)
    (keys : a.keys = (fork p l m r).allAddrs.toFinset)
    (stored : (fork p l m r).NodesStored a p)
    (items : DLLAt a ((sequenceOf l m r).map Item.addr))
    (levels : ∀ i ≤ h+1, DLLAt a ((fork p l m r).levelAt i))
    (sort : List.Pairwise (· < ·) ((sequenceOf l m r).map Item.key))
    (df : a.Disjoint f) (gp : g rRoot = .ptr p) :
    ∃ b g', releaseRoot.exec ⟨g,a ∪ f⟩ = some ⟨g',b ∪ f⟩ ∧
      Cutting l m r 0 b f ∧ g' rRoot = .ptr l.rootAddr ∧ g' rItem = g rItem ∧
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
  have dll {xs} (d : DLLAt a xs) (no : p ∉ xs) : DLLAt a2 xs := by
    have d' : DLLAt a0 xs := dllAt_of_lookup_eq_on d fun _ hx =>
      Finmap.lookup_erase_ne (fun e => no (e ▸ hx))
    exact (d'.congr_insert_struct hl (by decide)).congr_insert_struct hr' (by decide)
  refine ⟨a2,g3,ex,⟨disj_of_keys d0 k2,k2.trans eq,n,sort,?_,?_,⟨p,?_⟩,dll items ?_,
    by intro i hi; omega,?_⟩,rfl,rfl,rfl,rfl,by rw [k2]; exact keys_erase_card_le _ _⟩
  · exact (ls.reparent (newPar := l.rootAddr) nl hl).congr fun _ hx =>
      agreeStruct_insert_ne (lr hx (root_mem r))
  · have rs' : r.NodesStored a1 p := rs.congr fun _ hx => agreeStruct_insert_ne (lr (root_mem l) hx).symm
    exact rs'.reparent nr hr'
  · exact ms.congr (agreeStruct_trans
      (agreeStruct_insert_ne (fun e => ml (e.symm ▸ root_mem l)))
      (agreeStruct_insert_ne (fun e => mr (e.symm ▸ root_mem r))))
  · simp only [sequenceOf,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
    rintro ((hx|eq')|hx)
    · exact lp (List.mem_append_left _ hx) rfl
    · exact mp eq'.symm
    · exact rp (List.mem_append_left _ hx) rfl
  · intro i _
    by_cases hi : i ≤ h
    · apply dll
      · simpa [NTree.levelAt,fork,show i ≠ h+1 by omega] using levels i (by omega)
      · intro hi'
        rcases List.mem_append.mp hi' with hx|hx
        · exact lp (List.mem_append_right _ (node_mem hx)) rfl
        · exact rp (List.mem_append_right _ (node_mem hx)) rfl
    · rw [l.levelAt_gt (by omega : h < i),r.levelAt_gt (by omega : h < i)]
      intro k hk; simp at hk
