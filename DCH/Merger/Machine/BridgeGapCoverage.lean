module

public import DCH.Merger.Machine.BridgeGapInstall

/-! Discharge the horizontal-gap alternative of the tagged request
scheduler. A missing partner determines a unique source orientation and
a native call that installs the required incoming edge. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks BypassTable
open scoped Classical

theorem event_endpoints {S T : Finset Point} {l r a b : Point} (e : BridgeEvent S T l r a b) :
    a ∈ upperVertices S ∧ b ∈ upperVertices T := by
  cases e with
  | transverse _ _ _ ab cd _ _ _ _ _ _ => exact ⟨ab.1,cd.2.1⟩
  | leftRay _ au _ bv _ _ _ => exact ⟨au.1,bv⟩
  | rightRay _ vb _ av _ _ _ => exact ⟨av,vb.2.1⟩
  | gap av bv _ _ _ => exact ⟨av,bv⟩

theorem needed_mixed {I J : Inputs} {post : List Point} {e : Point × Point} (ex : exclusive J)
    (need : Needed I J post e) : Mixed J.left.toFinset J.right.toFinset e.1 e.2 := by
  obtain ⟨_,adj,absent⟩ := need
  have l := Finset.mem_union.mp (upperVertices_subset _ adj.1)
  have r := Finset.mem_union.mp (upperVertices_subset _ adj.2.1)
  by_cases inL : e.2 ∈ J.left
  · have miss : e.1 ∉ J.left := by simpa [chooseSide,inL,Inputs.side] using absent
    exact .inr ⟨l.resolve_left (fun h => miss (List.mem_toFinset.mp h)),fun h => miss (List.mem_toFinset.mp h),
      List.mem_toFinset.mpr inL,Finset.disjoint_left.mp ex (List.mem_toFinset.mpr inL)⟩
  · have miss : e.1 ∉ J.right := by simpa [chooseSide,inL,Inputs.side] using absent
    have rr := r.resolve_left (fun h => inL (List.mem_toFinset.mp h))
    exact .inl ⟨l.resolve_right (fun h => miss (List.mem_toFinset.mp h)),fun h => miss (List.mem_toFinset.mp h),
      rr,fun h => inL (List.mem_toFinset.mp h)⟩

/-- Unlike a genuine tagged crossing, a separator gap needs no supplied
event, partner, facing-cell pointer or clipping view. The routine starts
directly from its source headers and the two saved public guards. -/
theorem missing_gap_install_origin {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible=pre ++ p :: post)
    (gp : NoThreeCollinear (I.replace d p L).points) (ex : exclusive (I.replace d p L))
    (rev : Bool) {e : Point × Point} (need : Needed I (I.replace d p L) post e)
    (gap : Gap ((I.replace d p L).side rev).toFinset ((I.replace d p L).side (!rev)).toFinset e)
    (s : Mem) {xs ys : List Cell} {lh rh} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    (lp : xs.map Cell.point=UpperChain ((I.replace d p L).side rev).toFinset)
    (rp : ys.map Cell.point=UpperChain ((I.replace d p L).side (!rev)).toFinset)
    (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (lc : s.reg 1=word lo) (rc : s.reg 3=word hi) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c)
    {ls rs : List Saved} (lb : SavedRows s false xs ls) (rb : SavedRows s true ys rs)
    (loc : Point → ℕ) (ol : ∀ c ∈ xs, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c ∈ ys, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ c ∈ ys, loc c.point ∈ s.heap.keys) :
    ∃ (u : Mem) (w : ExecutedSearch), w.finish=e ∧ w.UsesTable (savedPairs ls ∪ savedPairs rs) ∧
      installGap.Runs s u (gapProbe.cost+6+searchCost w.departed.length) s.size ∧
      u.heap=setField s.heap (loc e.2) 5 (.ptr (loc e.1)) ∧ read u.heap (loc e.2) 5=some (.ptr (loc e.1)) ∧
      FromEvent ((I.replace d p L).side rev).toFinset ((I.replace d p L).side (!rev)).toFinset ls rs w := by
  let J := I.replace d p L
  let S := (J.side rev).toFinset
  let T := (J.side (!rev)).toFinset
  obtain ⟨c,k,ev,bound,low,apart⟩ := gap
  obtain ⟨cv,kv⟩ := event_endpoints ev
  have strict (s) (hs : s ∈ S) (t) (ht : t ∈ T) : s.1<t.1 := (bound _ hs).trans_lt (apart.trans_le (low _ ht))
  have xsNe : xs ≠ [] := by
    intro nil
    have m : c ∈ xs.map Cell.point := lp ▸ mem_upperChain.mpr cv
    simp [nil] at m
  obtain ⟨as,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast xsNe)
  let a := xs.getLast xsNe
  have ea : xs=as++[a] := eq
  have non : ys ≠ [] := by
    intro nil
    have m : k ∈ ys.map Cell.point := rp ▸ mem_upperChain.mpr kv
    simp [nil] at m
  let b := ys.head non
  obtain ⟨bs,eq'⟩ := List.head?_eq_some_iff.mp (List.head?_eq_some_head non)
  have eb : ys=b::bs := eq'
  have av : a.point ∈ upperVertices S := mem_upperChain.mp (lp ▸ List.mem_map_of_mem (f := Cell.point) (List.getLast_mem xsNe))
  have bv : b.point ∈ upperVertices T := mem_upperChain.mp (rp ▸ List.mem_map_of_mem (f := Cell.point) (List.head_mem non))
  have order := strict a.point (upperVertices_subset _ av) b.point (upperVertices_subset _ bv)
  have mix := needed_mixed ex need
  have choices : (e.1 ∈ S ∧ e.2 ∈ T) ∨ (e.2 ∈ S ∧ e.1 ∈ T) := by
    cases rev <;> rcases mix with f|b
    · exact .inl ⟨f.1,f.2.2.1⟩
    · exact .inr ⟨b.2.2.1,b.1⟩
    · exact .inr ⟨f.2.2.1,f.1⟩
    · exact .inl ⟨b.1,b.2.2.1⟩
  obtain ⟨el,er⟩ := choices.resolve_right (fun other => need.2.1.2.2.1.not_gt (strict _ other.1 _ other.2))
  obtain ⟨z,_,_,_,unique,call⟩ := install_separated_origin legal gone cut gp rev s (ea ▸ left) (eb ▸ right)
    (ea ▸ lp) (eb ▸ rp) order lo hi lg rg lc rc null zero lr rr lv rv (ea ▸ lb) (eb ▸ rb) loc (ea ▸ ol) (eb ▸ or_) (eb ▸ alive)
  obtain rfl := unique e need.2.1 el er
  simpa only [ite_eq_left need] using call

theorem missing_gap_install {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible=pre ++ p :: post)
    (gp : NoThreeCollinear (I.replace d p L).points) (ex : exclusive (I.replace d p L))
    (rev : Bool) {e : Point × Point} (need : Needed I (I.replace d p L) post e)
    (gap : Gap ((I.replace d p L).side rev).toFinset ((I.replace d p L).side (!rev)).toFinset e)
    (s : Mem) {xs ys : List Cell} {lh rh} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    (lp : xs.map Cell.point=UpperChain ((I.replace d p L).side rev).toFinset)
    (rp : ys.map Cell.point=UpperChain ((I.replace d p L).side (!rev)).toFinset)
    (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (lc : s.reg 1=word lo) (rc : s.reg 3=word hi) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c)
    {ls rs : List Saved} (lb : SavedRows s false xs ls) (rb : SavedRows s true ys rs)
    (loc : Point → ℕ) (ol : ∀ c ∈ xs, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c ∈ ys, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ c ∈ ys, loc c.point ∈ s.heap.keys) :
    ∃ (u : Mem) (w : ExecutedSearch), w.finish=e ∧ w.UsesTable (savedPairs ls ∪ savedPairs rs) ∧
      installGap.Runs s u (gapProbe.cost+6+searchCost w.departed.length) s.size ∧
      u.heap=setField s.heap (loc e.2) 5 (.ptr (loc e.1)) ∧ read u.heap (loc e.2) 5=some (.ptr (loc e.1)) := by
  obtain ⟨u,w,finish,table,run,heap,link,_⟩ := missing_gap_install_origin legal gone cut gp ex rev need gap s left right lp rp
    lo hi lg rg lc rc null zero lr rr lv rv lb rb loc ol or_ alive
  exact ⟨u,w,finish,table,run,heap,link⟩

end DCH.Merger.Physical.BridgeCode
