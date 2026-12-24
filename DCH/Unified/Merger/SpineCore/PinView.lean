module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.PinDecoded
public import DCH.Unified.Merger.SpineCore.PinTick
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}


theorem surveyView (live : ViewGraph x r base g tab) (cert : BareCertificate τ A x)
    (pad : TieBookWrapper.Padded I A) (ok : Compare.Uniform x τ) (sh : Shape τ A x c) :
    Survey x r g τ c := by
  refine ⟨sh.order,?_,?_,?_⟩
  · intro d
    have ord := upperChain_increasing (A.side d).toFinset
    rw [←pad.legal.side_canonical,←(cert.directions d).source,List.pairwise_map] at ord
    exact ord
  · intro z mz ma
    have mem : z ∈ History.plain x z.polarity := by rw [←sh.streams]; simp [mz]
    obtain ⟨a,b,match_,_⟩ := matches_of_mem cert pad.legal mem
    have vert : z.lo.vertex.eval τ ∈ upperVertices (A.side z.polarity).toFinset := by
      cases a with
      | selected k => rw [match_.2.1]; exact k.rays.vertex
      | equality i => rw [match_.2.1]; exact i.edge.2.1
    obtain ⟨j,mj⟩ : ∃ j, z.lo.vertex ∈ x.lane j :=
      (List.mem_append.mp ma).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have other : z.lo.vertex.eval τ ∈ upperVertices (A.side j).toFinset := by
      rw [←mem_upperChain,←pad.legal.side_canonical,←(cert.directions j).source]
      exact List.mem_map_of_mem mj
    rw [DisjointCoreFront.lane_side live.graph mj]
    have u := upperVertices_subset _ vert
    have l := upperVertices_subset _ other
    cases e : z.polarity <;> rw [e] at u <;> cases j
    · rfl
    · exact (Finset.disjoint_left.mp pad.apart u l).elim
    · exact (Finset.disjoint_left.mp pad.apart l u).elim
    rfl
  intro v mv z mz high s h f mask sp cur query
  have mem : z ∈ History.plain x z.polarity := by rw [←sh.streams];simp [mz]
  obtain ⟨a,b,l,u⟩ := matches_of_mem cert pad.legal mem
  have ref := sh.bounds (!z.polarity)
  rw [Bool.not_not] at ref
  obtain ⟨lo,hi⟩ := ref z mem a b l u
  have hit := (spine_scan x).sub mz
  cases high
  · rw [column,ite_eq_right (by decide),lo]
    exact Compare.viewRuns live mask sp cert pad ok hit (by simp) mv false true l cur query
  rw [column,ite_eq_left rfl,hi]
  exact Compare.viewRuns live mask sp cert pad ok hit (by simp) mv false true u cur query

theorem test_view (live : ViewGraph x r base g tab) (sv : Survey x r g τ c)
    (st : State x g h) (sp : Split s.heap h f) (mv : v ∈ x.all) (mz : z ∈ spine x)
    (cur : Cursor s a b head_ (v::vs) (z::zs)) (high : Bool) :
    ∃ y, (test high).Runs s y (3 + 1 + cost high) s.size ∧ y.heap = s.heap ∧
      Cursor y a b head_ (v::vs) (z::zs) ∧
      y.reg 14 = Shadow.bit (decide (column c high z ≤ (v.eval τ).1)) := by
  obtain ⟨_,_,lk,cache,_⟩ := live.graph.baseRows mv
  have rd := sp.read (Extract.view_read_mask live st.toMask mv
    (live.placed.loc _ (List.mem_toFinset.mpr mv) _ lk))
  obtain ⟨_,hit,lo,hi⟩ := siteView live st.toMask mz
  have vp : s.reg 18 = .ptr v.addr := cur.lane
  have zp : s.reg 19 = .ptr z.addr := cur.site
  let u := (s.put 0 (.ptr v.cache)).put 13 (.ptr (edge high z).addr)
  have ev : (prepare high).exec s = some u := by
    cases high
    · simp +decide [prepare,Step.exec,Store.put,vp,zp,rd,sp.read hit,u,edge,lo,viewLoc,DisjointCore.pinned,cache]
    simp +decide [prepare,Step.exec,Store.put,vp,zp,rd,sp.read hit,u,edge,hi,viewLoc,DisjointCore.pinned,cache]
  have pre : ((prepare high).toRoutine 20).Runs s u 3 s.size := (Step.sound _ _ ev).1
  obtain ⟨t,go,eq,val⟩ := sv.test v mv z mz high (u.base (R:=16) (K:=19)) _ _
    st.toMask sp rfl rfl
  have run := (check high).bank_runs (u.extra (R:=16) (K:=19)) go
  rw [Store.extend_base] at run
  let y := t.extend (u.extra (R:=16) (K:=19))
  have save (i : Fin 19) : y.reg (Fin.natAdd 16 i) = u.reg (Fin.natAdd 16 i) := by
    simp [y,Store.extend,Store.extra]
  have out : y.reg 14 = t.reg 14 := by
    change (y.base (R:=16) (K:=19)).reg 14 = _
    rw [show y.base (R:=16) (K:=19) = t from Store.base_extend ..]
  refine ⟨y,(Routine.seq_runs 20 pre run).mono le_rfl (max_le le_rfl le_rfl),eq,
    ⟨(save 0).trans cur.tape,(save 1).trans cur.root,(save 2).trans cur.lane,
      (save 3).trans cur.site,(save 4).trans cur.nil,(save 5).trans cur.head⟩,out.trans val⟩
def guardedMasked : Op := .seq inspectMasked filterSide

theorem guardedMasked_runs (live : ViewGraph x r base g tab) (st : State x g h) (sp : Split s.heap h f)
    (plain : ¬scalarTag g v.addr) (sv : Survey x r g τ c) (mz : z ∈ spine x)
    {pre : List Loc} (cut : x.lane d = pre ++ v::vs) (cur : Cursor s a b head_ (v::vs) (z::zs)) :
    ∃ u, guardedMasked.exec s = some u ∧ Cursor u a b head_ (v::vs) (z::zs) ∧
      u.heap = s.heap ∧ u.reg 14 = if Enabled x v ∧ v.side ≠ z.polarity then s.reg 14 else .nil := by
  obtain ⟨y,seen,now,hp,flag⟩ := inspectMasked_runs live st sp plain cut cur
  have part : Split y.heap h f := hp.symm ▸ sp
  have mv := inAll (show v ∈ x.lane d by simp [cut])
  have lt : pre.length < (x.lane d).length := by simp [cut]
  have eq : (x.lane d)[pre.length] = v := by simp [cut]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have rd := part.read (Extract.view_read_mask live st.toMask mv
    (live.placed.loc v (List.mem_toFinset.mpr mv) _ lk))
  obtain ⟨_,rdz,lo,_⟩ := siteView live st.toMask mz
  obtain ⟨⟨_,read,_,ptr,_⟩,ma,_⟩ := (Compare.viewAccess live st.toMask part).bound z ((spine_scan x).sub mz) z.lo (by simp)
  obtain ⟨_,cache,get⟩ := st.read (live.placed.cache z.lo.vertex (List.mem_toFinset.mpr ma))
  have q := get 3 (by decide)
  change _ = TieBookWrapper.bit z.lo.vertex.side at q
  rw [sv.origin z mz ma] at q
  have vp : y.reg 18 = .ptr v.addr := now.lane
  have zp : y.reg 19 = .ptr z.addr := now.site
  let u := (y.put 22 (TieBookWrapper.bit v.side)).put 23 (TieBookWrapper.bit z.polarity)
  have ev : guardedMasked.exec s = some (if v.side = z.polarity then u.put 14 .nil else u) := by
    have ne : TieBookWrapper.bit v.side = TieBookWrapper.bit z.polarity ↔ v.side = z.polarity := by
      cases v.side <;> cases z.polarity <;> simp [TieBookWrapper.bit]
    simp +decide [guardedMasked,seen,filterSide,Step.seqList,Step.exec,Store.put,vp,zp,rd,part.read rdz,
      lo,read,ptr,part.read cache,q,u,viewLoc,DisjointCore.pinned,locRow,ne]
    split <;> rfl
  refine ⟨_,ev,?_,?_,?_⟩
  · split <;> exact ⟨now.tape,now.root,now.lane,now.site,now.nil,now.head⟩
  · split <;> exact hp
  by_cases same : v.side = z.polarity <;> simp +decide [same,u,Store.put,flag]

end Pin
end DCH.Unified.Merger.SpineCore.Init
