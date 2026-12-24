module

public import DCH.Merger.Machine.BridgeFind
public import DCH.Merger.TranslateBypasses

/-! A single collection of saved bypasses serves every event window.
Only four bounded head pointers are needed. An exterior target found
in the unchanged directory is rejected by the native bound comparison. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice BypassTable
open scoped Classical

structure Saved where
  row : ℕ
  origin : Cell
  dest : Cell

def Saved.pair (s : Saved) := (s.origin.point,s.dest.point)
def Saved.arc (s : Saved) : Arc := ⟨s.row,s.origin.addr,s.dest⟩
def Saved.directed (s : Saved) (f : Bool) : Prop := if f then s.origin.point.1<s.dest.point.1 else s.dest.point.1<s.origin.point.1

def savedArcs (es : List Saved) (f : Bool) := (es.filter (fun e => decide (e.directed f))).map Saved.arc
def savedPairs (es : List Saved) := (es.map Saved.pair).toFinset

theorem saved_mem {e : Saved} {es : List Saved} (h : e∈es) : e.pair∈savedPairs es := List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem saved_unique {es : List Saved} (sep : GeometricallySeparated (savedPairs es)) {a b : Saved} {f : Bool}
    (ma : a∈es) (mb : b∈es) (start : a.origin.point=b.origin.point) (dirA : a.directed f) (dirB : b.directed f) :
    a.dest.point=b.dest.point := by
  by_contra ne
  have cmp := sep a.pair (saved_mem ma) b.pair (saved_mem mb) (fun e => ne (congrArg Prod.snd e))
  cases f <;> simp [Saved.pair,Saved.directed,start] at dirA dirB cmp <;> grind

theorem rawSound {c i es f} (hit : targetCell i (savedArcs es f)=some c) :
    ∃ e∈es,e.directed f ∧ e.origin.addr=i ∧ e.dest=c := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    by_cases dir : e.directed f
    · by_cases same : e.origin.addr=i
      · exact ⟨e,List.mem_cons_self,dir,same,by simpa [savedArcs,dir,targetCell,Saved.arc,same] using hit⟩
      · obtain ⟨x,h,dx,s,d⟩ := ih (by simpa [savedArcs,dir,targetCell,Saved.arc,same] using hit)
        exact ⟨x,List.mem_cons_of_mem _ h,dx,s,d⟩
    · obtain ⟨x,h,dx,s,d⟩ := ih (by simpa [savedArcs,dir] using hit)
      exact ⟨x,List.mem_cons_of_mem _ h,dx,s,d⟩

theorem rawExists {i es f} {e : Saved} (mem : e∈es) (dir : e.directed f) (at_ : e.origin.addr=i) :
    (targetCell i (savedArcs es f)).isSome := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    by_cases da : a.directed f
    · by_cases eq : a.origin.addr=i
      · simp [savedArcs,da,targetCell,Saved.arc,eq]
      · have m := (List.mem_cons.mp mem).resolve_left (fun eqa => eq (eqa ▸ at_))
        simpa [savedArcs,da,targetCell,Saved.arc,eq] using ih m
    · have m := (List.mem_cons.mp mem).resolve_left (fun eqa => da (eqa ▸ dir))
      simpa [savedArcs,da] using ih m

/-- The retained view is an actual contiguous prefix or suffix of a
strict source. Both point identity and address identity are unique
on that source, including the part outside the event view. -/
structure Contiguous {S : Finset Point} {A : SearchChain S} {side : Bool} (t : Tape A side) (all_ : List Cell) : Prop where
  member : ∀ i<A.length,t.cell i∈all_
  addresses : (all_.map Cell.addr).Nodup
  points : (all_.map Cell.point).Nodup
  split : ∀ c∈all_, (∃ i<A.length,t.cell i=c) ∨ (∀ k<A.length,(t.cell k).point.1<c.point.1) ∨ (∀ k<A.length,c.point.1<(t.cell k).point.1)

theorem face_contiguous {h S side q} (v : FacingRow h S side q) (full : (if side then v.extra++v.xs else v.xs++v.extra).map Cell.point=UpperChain S) :
    Contiguous v.tape (if side then v.extra++v.xs else v.xs++v.extra) := by
  obtain ⟨_,cell,_,len⟩ := v.data
  let A := (chosenChain S side q).search
  have mem (i) (hi : i<A.length) : v.tape.cell i∈v.xs := by rw [cell,atCell_eq (len ▸ hi)];exact List.getElem_mem ..
  let w := if side then v.extra++v.xs else v.xs++v.extra
  have ord : w.Pairwise (fun a b => a.point.1<b.point.1) := by
    have co : (w.map Cell.point).Pairwise (fun a b => a.1<b.1) := by rw [show w.map Cell.point=UpperChain S from full];exact upperChain_increasing S
    exact (List.pairwise_map (f:=Cell.point) (R:=fun (u v : Point) => u.1<v.1)).mp co
  refine ⟨fun i hi => ?_,(List.nodup_cons.mp v.thread.unique).2,?_,?_⟩
  · cases side
    · exact List.mem_append_left _ (mem i hi)
    · exact List.mem_append_right _ (mem i hi)
  · rw [full];exact (upperChain_increasing S).imp (fun h e => h.ne (congrArg Prod.fst e))
  · intro c hc
    by_cases inside : c∈v.xs
    · obtain ⟨i,hi,eq⟩ := List.getElem_of_mem inside
      exact .inl ⟨i,len ▸ hi,by rw [cell,atCell_eq hi,eq]⟩
    · cases side with
      | false =>
        have extra : c∈v.extra := (List.mem_append.mp hc).resolve_left inside
        exact .inr (.inl (fun k hk => (List.pairwise_append.mp ord).2.2 _ (mem k hk) _ extra))
      | true =>
        have extra : c∈v.extra := (List.mem_append.mp hc).resolve_right inside
        exact .inr (.inr (fun k hk => (List.pairwise_append.mp ord).2.2 _ extra _ (mem k hk)))

def fullTables {S : Finset Point} {A : SearchChain S} {side : Bool} (t : Tape A side) (jump : Bypasses)
    (all_ : List Cell) (layout : Contiguous t all_) (es : List Saved) (fits : es.length≤12)
    (live : ∀ e∈es,e.origin∈all_ ∧ e.dest∈all_) (sep : GeometricallySeparated (savedPairs es))
    (choice : jump side=lookup (restrictPairs A (savedPairs es))) : Tables t jump where
  arcs := savedArcs es
  fits f := (List.length_map ..).le.trans ((List.length_filter_le ..).trans fits)
  target i _ f j hit := by
    rw [choice] at hit
    exact ⟨(restrict_lookup A hit).2.1,(lookup_mem hit).2⟩
  value i hi f := by
    let P := savedPairs es
    let pos := t.cell i
    let cells := savedArcs es f
    let raw := targetCell pos.addr cells
    change raw=(jump side i f).map t.cell ∨ _
    have fromAddr {e : Saved} (m : e∈es) (at_ : e.origin.addr=pos.addr) : e.origin=pos :=
      List.inj_on_of_nodup_map layout.addresses (live e m).1 (layout.member i hi) at_
    have align {c d : Cell} (cm : c∈all_) (dm : d∈all_) (eq : c.point=d.point) := List.inj_on_of_nodup_map layout.points cm dm eq
    have atPos : pos.point=(A.node i).point := t.position hi
    have found {j} (hit : jump side i f=some j) : raw=some (t.cell j) := by
      rw [choice] at hit
      obtain ⟨_,hj,pair⟩ := restrict_lookup A hit
      obtain ⟨e,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp pair)
      have from_ := align (live e mem).1 (layout.member i hi) ((congrArg Prod.fst eq).trans atPos.symm)
      have to_ := align (live e mem).2 (layout.member j hj) ((congrArg Prod.snd eq).trans (t.position hj).symm)
      have direction := (lookup_mem hit).2
      have dir : e.directed f := by
        cases f <;> simp [Saved.directed,from_,to_] <;> first | exact (t.ordered hj hi).mp direction | exact (t.ordered hi hj).mp direction
      have some_ := rawExists mem dir (congrArg Cell.addr from_)
      obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp some_
      obtain ⟨w,m,walk,src,dst⟩ := rawSound ok
      have equal := saved_unique sep m mem (congrArg Cell.point ((fromAddr m src).trans from_.symm)) walk dir
      have same := align (live w m).2 (live e mem).2 equal
      exact ok.trans (congrArg some (dst.symm.trans (same.trans to_)))
    cases hit : jump side i f with
    | some j => exact .inl (found hit)
    | none =>
      cases got : raw with
      | none => exact .inl rfl
      | some c =>
        obtain ⟨e,m,dir,src,end_⟩ := rawSound got
        have start := fromAddr m src
        have endpoint := (live e m).2
        rcases layout.split _ endpoint with ⟨k,hk,eq⟩|high|low
        · have paired : ((A.node i).point,(A.node k).point)∈P := by
            have same : ((A.node i).point,(A.node k).point)=e.pair := Prod.ext
              (atPos.symm.trans (congrArg Cell.point start.symm)) ((t.position hk).symm.trans (congrArg Cell.point eq))
            exact same ▸ saved_mem m
          have member := (mem_restrictPairs A).mpr ⟨hi,hk,paired⟩
          have order : (if f then i < k else k < i) := by
            cases f <;> simp [Saved.directed,start,←eq,pos] at dir <;> first | exact (t.ordered hi hk).mpr dir | exact (t.ordered hk hi).mpr dir
          have present := (makeBypass (separated_restriction A sep) member f order).source
          change lookup (restrictPairs A (savedPairs es)) i f=some k at present
          rw [choice,present] at hit;contradiction
        · right;refine ⟨rfl,c,got,?_⟩
          cases f with
          | true => simpa [←end_] using high
          | false => exact (lt_asymm (high i hi) (show e.dest.point.1<pos.point.1 by simpa [Saved.directed,start] using dir)).elim
        · right;refine ⟨rfl,c,got,?_⟩
          cases f with
          | false => simpa [←end_] using low
          | true => exact (lt_asymm (low i hi) (show pos.point.1<e.dest.point.1 by simpa [Saved.directed,start] using dir)).elim

end DCH.Merger.Physical.BridgeCode
