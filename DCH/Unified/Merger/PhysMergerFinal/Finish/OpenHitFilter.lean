module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitCoverage
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitRequests
import Mathlib.Tactic

/-! Filtering a hit column forgets both endpoint requests from each removed site. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
open PointerMachine DisjointCore DisjointCoreBack
open TieBookWrapper (bit)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {index : Loc → ℕ} {zl x w zr z : SiteData} {left right : Bool}
  {M : Layout} {dst : Data} {src : Bool → List SiteData} {gone : List SiteData}
  {book : Journal} {d : Bool} {s : HitBalance.Slot} {n : ℕ} {e : BoundRec} {l : Line}

theorem seen (index : Loc → ℕ) (m : z ∈ dropped zl x w zr left right) (d : Bool) :
    ∃ i, entry (log index zl x w zr left right) i = hit index z (z.endAt d) := by
  rcases List.mem_append.mp m with a|a
  · cases left
    · contradiction
    rcases List.mem_cons.mp a with rfl|a
    · cases d
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    obtain rfl := List.mem_singleton.mp a
    cases d
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  cases right
  · contradiction
  rcases List.mem_cons.mp a with rfl|a
  · cases d
    · exact ⟨4,rfl⟩
    exact ⟨5,rfl⟩
  obtain rfl := List.mem_singleton.mp a
  cases d
  · exact ⟨6,rfl⟩
  exact ⟨7,rfl⟩

theorem seen_origin (index : Loc → ℕ) (m : z ∈ dropped zl x w zr left right) (d : Bool) :
    ∃ i, entryOrigin (log index zl x w zr left right) i = origin index true z (z.endAt d) := by
  rcases List.mem_append.mp m with a|a
  · cases left
    · contradiction
    rcases List.mem_cons.mp a with rfl|a
    · cases d
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    obtain rfl := List.mem_singleton.mp a
    cases d
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  cases right
  · contradiction
  rcases List.mem_cons.mp a with rfl|a
  · cases d
    · exact ⟨4,rfl⟩
    exact ⟨5,rfl⟩
  obtain rfl := List.mem_singleton.mp a
  cases d
  · exact ⟨6,rfl⟩
  exact ⟨7,rfl⟩


theorem cases_origin (index : Loc → ℕ) (zl x w zr : SiteData) (left right : Bool) (i : Fin 8) :
    let e := entryOrigin (log index zl x w zr left right) i
    e = blank ∨ ∃ z ∈ dropped zl x w zr left right, ∃ d, (z.endAt d).kind = .established ∧
      e = (.ptr z.addr,.ptr (index (z.endAt d).vertex),.nil) := by
  let book := log index zl x w zr left right
  let e := entryOrigin book i
  have eq : (List.finRange 8).map (entryOrigin book) =
      [origin index left zl zl.lo,origin index left zl zl.hi,
       origin index left x x.lo,origin index left x x.hi,
       origin index right w w.lo,origin index right w w.hi,
       origin index right zr zr.lo,origin index right zr zr.hi] := rfl
  have mem : e ∈ (List.finRange 8).map (entryOrigin book) :=
    List.mem_map_of_mem (List.mem_finRange i)
  rw [eq] at mem
  by_cases none : e = blank
  · exact .inl none
  have off (z : SiteData) (b : BoundRec) : origin index false z b = blank := by
    simp [origin]
  have exists_ : ∃ z ∈ dropped zl x w zr left right, ∃ d, e = origin index true z (z.endAt d) := by
    cases left <;> cases right <;>
      simp [dropped,off,SiteData.endAt,none,Bool.exists_bool] at mem ⊢ <;> tauto
  obtain ⟨z,m,d,read⟩ := exists_
  unfold origin at read
  split at read
  · rename_i h
    exact .inr ⟨z,m,d,h.2,read⟩
  contradiction

def Assigned (M : Layout) (dst : Data) (index : Loc → ℕ) (gone : List SiteData) : Prop :=
  ∀ z ∈ gone, ∀ d, (z.endAt d).kind = .established → ∀ l ∈ (z.endAt d).line, l.hitB.isSome →
    ∃ a s, s ∈ HitBalance.slots dst a ∧
      l.route.getD (l.hitA.getD (z.endAt d).vertex).addr = address names s ∧
      l.route.getD (index (l.hitA.getD (z.endAt d).vertex)) = address M s ∧
      l.route.isSome = M.cut (address M s)

theorem Assigned.valid (a : Assigned M dst index (dropped zl x w zr left right)) (i : Fin 8) :
    let e := entry (log index zl x w zr left right) i
    e = blank ∨ ∃ d s, s ∈ HitBalance.slots dst d ∧
      e.2.1 = .ptr (address M s) ∧ e.2.2 = bit (M.cut (address M s)) := by
  rcases log_cases index zl x w zr left right i with b|⟨z,m,k,est,l,ml,h,eq⟩
  · exact .inl b
  obtain ⟨_,_,slot,_,addr,cut⟩ := a z m k est _ ml h
  exact .inr ⟨_,_,slot,by rw [eq,addr],by rw [eq,addr,cut]⟩

theorem source_removed {i : ℕ}
    (m : marks (log index zl x w zr left right) i (.ptr n)) :
    n ∈ (dropped zl x w zr left right).map SiteData.addr := by
  obtain ⟨j,_,sender⟩ := m
  rcases log_cases index zl x w zr left right j with b|⟨z,m,k,est,l,ml,h,eq⟩
  · rw [b] at sender;contradiction
  rw [eq] at sender
  exact List.mem_map.mpr ⟨_,m,Word.ptr.inj sender⟩

theorem Assigned.removed (a : Assigned M dst index (dropped zl x w zr left right))
    (ok : dst.bodyIds.Nodup) (slot : s ∈ HitBalance.slots dst d)
    (m : z ∈ dropped zl x w zr left right) (k : Bool)
    (dest : targetAddr (z.endAt k) = some (address names s)) :
    marks (log index zl x w zr left right) (address M s) (.ptr z.addr) := by
  obtain ⟨i,read⟩ := seen index m k
  by_cases est : (z.endAt k).kind = .established
  case neg => simp [targetAddr,est] at dest
  cases ml : (z.endAt k).line with
  | none => simp [targetAddr,est,ml] at dest
  | some l =>
    by_cases h : l.hitB.isSome
    case neg => simp [targetAddr,est,ml,h] at dest
    obtain ⟨c,v,hv,key,addr,_⟩ := a z m k est l ml h
    simp only [targetAddr,ite_eq_left est,ml,Option.bind_some,ite_eq_left h,Option.some.injEq] at dest
    obtain rfl := ((unique_names ok).distinct hv slot (key.symm.trans dest)).2
    refine ⟨i,?_⟩
    simp [read,hit,est,ml,h,addr]

private theorem erase_column {ss : List SiteData}
    (active : ∀ z ∈ ss, z.addr ∈ gone.map SiteData.addr →
      ∀ k, targetAddr (z.endAt k) = some (address names s) →
        marks book (address M s) (.ptr z.addr))
    (away : ∀ z ∈ ss, z.addr ∉ gone.map SiteData.addr → ¬marks book (address M s) (.ptr z.addr)) :
    ((requests names ss (address names s)).filter
      (fun w => decide (¬marks book (address M s) w))) =
      requests names (ss.filter fun z => decide (z.addr ∉ gone.map SiteData.addr)) (address names s) := by
  induction ss with
  | nil => rfl
  | cons z zs ih =>
    specialize ih (fun _ m => active _ (.tail _ m)) (fun _ m => away _ (.tail _ m))
    simp only [requests,List.flatMap_cons,List.filter_append] at ih ⊢
    rw [ih]
    by_cases inside : z.addr ∈ gone.map SiteData.addr
    · have off (k : Bool) : (writes names z k (address names s)).filter
          (fun w => decide (¬marks book (address M s) w)) = [] := by
        rw [names_write]
        split
        case isTrue h => simp [active _ List.mem_cons_self inside _ h]
        rfl
      rw [off,off,List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using not_not.mpr inside)]
      simp only [List.nil_append]
    have no := away z List.mem_cons_self inside
    have keep (k : Bool) : (writes names z k (address names s)).filter
          (fun w => decide (¬marks book (address M s) w)) = writes names z k (address names s) := by
      rw [names_write]
      split
      · simp [no]
      rfl
    rw [keep,keep,List.filter_cons_of_pos (by exact decide_eq_true inside),List.flatMap_cons]

theorem Assigned.coverage {base : List SiteData}
    (a : Assigned M dst index (dropped zl x w zr left right))
    (orig : ∀ z ∈ dropped zl x w zr left right, ∀ k, ∃ v ∈ dst.all,
      (z.endAt k).vertex.addr = v.addr ∧ index (z.endAt k).vertex = M.index v)
    (ok : dst.bodyIds.Nodup) (unique : (base.map SiteData.addr).Nodup)
    (include_ : ∀ d, src d ⊆ base)
    (sub : dropped zl x w zr left right ⊆ base) :
    Coverage (log index zl x w zr left right) M dst src (fun d =>
      (src d).filter fun z => decide (z.addr ∉ (dropped zl x w zr left right).map SiteData.addr)) := by
  refine ⟨a.valid,?_,?_,?_⟩
  · intro i
    rcases cases_origin index zl x w zr left right i with no|⟨z,m,k,_,read⟩
    · exact .inl (by rw [no];rfl)
    obtain ⟨v,mv,_,eq⟩ := orig z m k
    exact .inr ⟨v,mv,by rw [read,eq]⟩
  swap
  · intro d z mz k kind v mv addr
    rw [List.mem_filter,decide_eq_true_eq,and_iff_right mz,not_not]
    constructor
    · rintro ⟨i,_,ptr⟩
      rcases cases_origin index zl x w zr left right i with no|⟨t,m,_,_,read⟩
      · rw [no] at ptr;contradiction
      rw [read] at ptr
      exact List.mem_map.mpr ⟨t,m,Word.ptr.inj ptr⟩
    intro key
    obtain ⟨t,m,eq⟩ := List.mem_map.mp key
    obtain rfl := List.inj_on_of_nodup_map unique (sub m) (include_ _ mz) eq
    obtain ⟨u,mu,rd,h⟩ := orig _ m k
    have same : u = v := by
      simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at ok
      exact List.inj_on_of_nodup_map ok.1.1.1.1 mu mv (rd.symm.trans addr)
    subst u
    obtain ⟨i,read⟩ := seen_origin index m k
    exact ⟨i,by simp [read,origin,kind,h]⟩
  intro d s slot
  apply List.Perm.of_eq
  refine erase_column ?_ (fun _ _ neq sender => neq (source_removed sender))
  intro z mz m
  obtain ⟨v,mv,eq⟩ := List.mem_map.mp m
  obtain rfl := List.inj_on_of_nodup_map unique (sub mv) (include_ _ mz) eq
  exact a.removed ok slot mv

end DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
