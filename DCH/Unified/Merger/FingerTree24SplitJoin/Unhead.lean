module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Restore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

theorem unhead_exec {H : ℕ} {t : NTree H} {m : Item} {a f : Rows} {g : Reg}
    (hd : Head t m a) (df : a.Disjoint f) (io : Handles t m g)
    (sort : List.Pairwise (· < ·) (t.inOrder.map Item.key)) :
    ∃ c b host, (sever rItem rPay).exec ⟨g,a ∪ f⟩ = some ⟨g,c ∪ (b ∪ f)⟩ ∧
      c.Disjoint (b ∪ f) ∧ b.Disjoint f ∧ c.keys = {m.addr} ∧ ItemStored c host m ∧
      Tree24Model t.rootAddr t.inOrder t.credit b := by
  have ne : t.allItemAddrs ≠ [] := by simpa [NTree.allItemAddrs] using t.inOrder_nonempty
  have fy := List.head?_eq_some_head ne
  have gy := io.gy
  rw [fy] at gy
  obtain ⟨out,ex,do',ch,_,di⟩ := sever_exec df io.gm gy io.gn
    (show [m.addr].getLast? = some m.addr from rfl) fy
    (List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hd.nd).1 (List.mem_append_left _ h),
      (List.nodup_append.mp (List.nodup_cons.mp hd.nd).2).1⟩) hd.dll
  obtain ⟨c,b,eq,d,kc,kb⟩ := partition_rows (xs := [m.addr]) (ys := t.allAddrs)
    hd.nd (ch.keys.trans hd.keys)
  have ble : ∀ i ∈ t.allAddrs, b.lookup i = out.lookup i :=
    fun _ h => restrict_rows (eq.trans (Finmap.union_comm_of_disjoint d)) kb h
  rw [eq] at do' ex
  rw [Finmap.union_assoc] at ex
  obtain ⟨dc,db⟩ := (Finmap.disjoint_union_left ..).mp do'
  obtain ⟨host,mid⟩ := hd.mid
  obtain ⟨nm,nt⟩ := List.nodup_cons.mp hd.nd
  refine ⟨c,b,host,ex,(Finmap.disjoint_union_right ..).mpr ⟨d,dc⟩,db,by simpa using kc,
    mid.congr (agreeStruct_trans (ch.structural _) (agreeStruct_of_lookup_eq (restrict_rows eq kc (by simp)))),
    H,t,rfl,rfl,nt,sort,kb,hd.node.congr (fun i hi =>
      agreeStruct_trans (ch.structural _) (agreeStruct_of_lookup_eq (ble _ hi))),
    dllAt_of_lookup_eq_on di (fun _ hx => ble _ (List.mem_append_left _ hx)),?_,rfl⟩
  intro i _
  refine dllAt_of_lookup_eq_on (hd.levels i) fun x hx => ?_
  have mm : x ∈ t.allAddrs := List.mem_append_right _ (node_mem hx)
  exact (ble _ mm).trans (ch.other _ (fun e => nm (e ▸ mm))
    (nodup_ne_of_mem_lr nt (List.mem_of_head? fy) (node_mem hx)).symm)

def partPair := Routine.seq rGuard pairRoutine ((sever rItem rPay).toRoutine rGuard)

theorem partPair_runs {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a f : Rows} {g : Reg}
    (j : Cutting l m r 0 a f) (gl : g rRoot = .ptr l.rootAddr) (gm : g rItem = .ptr m.addr)
    (gr : g rKey = .ptr r.rootAddr) (gn : g rNull = .nil) :
    ∃ t, partPair.Runs ⟨g,a ∪ f⟩ t (pairCost (min A B) + 1 + (sever rItem rPay).cost) (a ∪ f).keys.card ∧
      Apart l.inOrder m r.inOrder (l.credit + r.credit) f t := by
  obtain ⟨u,b,c,run,d,df,ml,hd,root,io,prev⟩ := pairRoutine_runs j gl gm gr gn
  obtain ⟨dl,dc⟩ := (Finmap.disjoint_union_left ..).mp df
  have dis := (Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ d,dc⟩
  have ord := j.sorted
  rw [sequenceOf,List.map_append,List.pairwise_append] at ord
  obtain ⟨v,z,host,ex,dv,dz,kv,ic,mr⟩ := unhead_exec hd dis io ord.2.1
  rw [← Finmap.union_assoc,Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ d)] at ex
  have full := Routine.seq_runs rGuard run ((sever rItem rPay).sound rGuard ex).1
  refine ⟨_,full.mono le_rfl ?_,⟨b,z,v,l.rootAddr,r.rootAddr,l.credit,r.credit,host,rfl,
    dv,dz,dl,ml,mr,kv,ic,root,io.gr,rfl⟩,io.gm,io.gy,io.gn,prev⟩
  have az : (sever rItem rPay).allocs = 0 := rfl
  rw [az,Nat.add_zero]
  exact max_le le_rfl run.output_size
